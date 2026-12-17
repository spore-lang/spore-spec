"""Build review material and validate package-local translations of public documentation."""

from __future__ import annotations

import hashlib
import json
import re
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from markdown_it import MarkdownIt

from spore_spec.documentation import Entry, Reference

PACKAGE = "stdlib"
CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f-\x9f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]")
MAX_FILE = 2**20
SLOT = re.compile(r"^\{\{code\.[1-9][0-9]*\}\}$", re.MULTILINE)


def digest(data: object) -> str:
    encoded = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return "v1:sha256:" + hashlib.sha256(encoded.encode()).hexdigest()


def interface(ref: Reference, item: Entry) -> list[dict[str, Any]]:
    chain = []
    parts = item.name.split(".")
    for i in range(1, len(parts) + 1):
        node = item if i == len(parts) else ref.parent(".".join(parts[:i]))
        if node is None:
            raise ValueError(f"unresolved container of {item.name}")
        chain.append(
            {
                "name": node.name,
                "kind": node.kind,
                "visibility": node.visibility,
                "origin": node.origin,
                "tokens": node.tokens,
            }
        )
    return chain


def _example(ref: Reference, key: str) -> dict[str, Any]:
    e = ref.examples[key]
    return {
        "key": key,
        "source": re.sub(r"\r\n?|[\u2028\u2029]", "\n", e.source),
        "stop": e.stop,
        "type": e.type,
        "value": e.value,
    }


@dataclass(frozen=True)
class Material:
    module: str
    source: dict[str, Any]
    based_on: str = field(init=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "based_on", digest(self.source))

    @property
    def key(self) -> str:
        return self.source["kind"] + ":" + self.source["name"]


def materials(ref: Reference) -> dict[str, Material]:
    common = {"format": 1, "package": PACKAGE, "source_language": ref.source_language}
    result = {}
    for e in ref.entries.values():
        source = dict(
            **common,
            kind=e.kind,
            name=e.name,
            text=e.docstring,
            deprecated=e.deprecated,
            interface=interface(ref, e),
            examples=[_example(ref, k) for k in e.examples],
            target=None,  # Keep the v1 digest stable for unchanged declarations.
        )
        item = Material(e.module, source)
        result[item.key] = item
    for name, title in ref.groups.items():
        item = Material("groups", dict(**common, name=name, kind="group", title=title))
        result[item.key] = item
    return result


def code_slots(text: str) -> tuple[str, dict[str, str]]:
    lines = text.split("\n")
    slots = {}
    template = []
    previous = 0
    for token in MarkdownIt("commonmark").parse(text):
        if token.type in {"fence", "code_block"} and token.map:
            start, end = token.map
            key = "{{code." + str(len(slots) + 1) + "}}"
            slots[key] = "\n".join(lines[start:end])
            template.extend(lines[previous:start])
            template.append(key)
            previous = end
    template.extend(lines[previous:])
    return "\n".join(template), slots


def _protected(text: str, *, translated: bool) -> Counter[tuple[str, str]]:
    protected: Counter[tuple[str, str]] = Counter()
    for block in MarkdownIt("commonmark").parse(text):
        for token in [block, *(block.children or [])]:
            if token.type == "code_inline":
                protected["code", token.content] += 1
            elif token.type == "link_open":
                protected["link", str(token.attrGet("href"))] += 1
            elif token.type in {"fence", "code_block"}:
                protected[token.type, token.info + "\n" + token.content] += 1
            elif translated and token.type in {"image", "html_inline", "html_block"}:
                raise ValueError("HTML and images are forbidden")
            elif translated and CONTROL.search(token.content):
                raise ValueError("control characters are forbidden")
    return protected


def _translate(source: str, value: str) -> str:
    _, slots = code_slots(source)
    if SLOT.findall(value) != list(slots) or value.count("{{code.") != len(slots):
        raise ValueError("missing, reordered or repeated code slots")
    if re.search(r"\]\s*\(\s*(?:javascript|data|file|vbscript):", value, re.I):
        raise ValueError("unsafe link")
    if any(t.type in {"fence", "code_block"} for t in MarkdownIt("commonmark").parse(value)):
        raise ValueError("use code slots instead of literal code")
    text = SLOT.sub(lambda match: slots[match[0]], value)
    if _protected(source, translated=False) != _protected(text, translated=True):
        raise ValueError("changed code or link targets")
    return text


@dataclass
class Record:
    status: str
    fields: dict[str, str] = field(default_factory=dict)
    reason: str = ""
    based_on: str = ""


def _validate(material: Material, row: dict[str, Any]) -> Record:
    source = material.source
    keys = ("title",) if source["kind"] == "group" else ("text", "deprecated")
    if set(row) - set(keys) - {"name", "kind", "based_on"}:
        raise ValueError("unauthorized fields")
    revision = row.get("based_on")
    if not isinstance(revision, str) or not re.fullmatch(r"v1:sha256:[0-9a-f]{64}", revision):
        raise ValueError("invalid revision")
    if material.based_on != revision:
        return Record("outdated", based_on=revision)
    fields = {}
    for key in keys:
        if source.get(key) is None and key not in row:
            continue
        value = row.get(key)
        if not source.get(key) or not isinstance(value, str) or not value.strip():
            raise ValueError(f"missing or unexpected {key}")
        if CONTROL.search(value) or (key == "title" and "\n" in value):
            raise ValueError("invalid text")
        fields[key] = _translate(source[key], value)
    return Record("current", fields, based_on=revision)


@dataclass
class Catalog:
    language: str
    records: dict[str, Record]
    errors: list[str] = field(default_factory=list)

    def summary(self) -> dict[str, Any]:
        counts = Counter(record.status for record in self.records.values())
        counts["invalid"] += len(self.errors)
        return {
            "language": self.language,
            "counts": dict(counts),
            "errors": self.errors,
            "entries": {key: record.status for key, record in self.records.items()},
            "reasons": {key: r.reason for key, r in self.records.items() if r.reason},
        }


def _rows(path: Path, language: str) -> list[dict[str, Any]]:
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_FILE:
        raise ValueError("unsafe or oversized file")
    data = tomllib.loads(path.read_text(encoding="utf8"))
    rows = data.pop("entry", [])
    if (
        data != {"format": 1, "language": language, "module": path.stem}
        or type(data.get("format")) is not int
    ):
        raise ValueError("wrong format, language or module")
    if not isinstance(rows, list) or not all(isinstance(row, dict) for row in rows):
        raise ValueError("expected [[entry]] records")
    return rows


def read_catalog(root: Path, language: str, items: dict[str, Material]) -> Catalog:
    """Only walk a registered directory. Never use a reader's locale as a path."""
    catalog = Catalog(language, {k: Record("missing") for k in items})
    directory = root / language
    if root.is_symlink() or directory.is_symlink():
        catalog.errors.append("unsafe locales directory")
        return catalog
    if not root.exists():
        return catalog
    try:
        matches = [p.name for p in root.iterdir() if p.name.casefold() == language.casefold()]
        if not matches:
            return catalog
        if matches != [language]:
            raise ValueError("ambiguous locale directory or wrong case")
        paths = sorted(directory.iterdir())
    except (OSError, ValueError) as error:
        catalog.errors.append(str(error))
        return catalog
    seen = set()
    for path in paths:
        if path.suffix != ".toml":
            catalog.errors.append(f"unexpected resource: {path.name}")
            continue
        try:
            rows = _rows(path, language)
        except (OSError, ValueError, RecursionError) as error:
            catalog.errors.append(f"{path.name}: {error}")
            continue
        for row in rows:
            if not all(isinstance(row.get(k), str) and row[k] for k in ("kind", "name")):
                catalog.errors.append(f"{path.name}: missing identity")
                continue
            key = row["kind"] + ":" + row["name"]
            try:
                if key in seen:
                    raise ValueError("duplicate translation")
                seen.add(key)
                material = items.get(key)
                if not material:
                    catalog.records[key] = Record("orphaned")
                    continue
                if material.module != path.stem:
                    raise ValueError("wrong module")
                catalog.records[key] = _validate(material, row)
            except (ValueError, RecursionError) as error:
                catalog.records[key] = Record("invalid", reason=str(error))
    return catalog

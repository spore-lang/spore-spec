"""The public reference shared by spec checks, terminal lookup and offline readers."""

from __future__ import annotations

import re
import tomllib
from bisect import bisect_right
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from langcodes import Language, LanguageTagError
from markdown_it import MarkdownIt

from spore_spec.catalog import relative_source
from spore_spec.conformance.evidence import iter_evidence_verdicts, list_evidence_files
from spore_spec.models import CaseSpec
from spore_spec.ohm import OhmResult, parse_batch


@dataclass
class Entry:
    name: str
    kind: str
    module: str
    file: str
    line: int
    start: int
    end: int
    docstring: str
    tokens: list[str] = field(default_factory=list)
    definition: bool = False
    signature: str = ""
    visibility: str = "pub"
    origin: str | None = None
    target: str | None = None
    group: str | None = None
    group_id: str | None = None
    doc_offsets: list[int] = field(default_factory=list)
    since: str | None = None
    deprecated: str | None = None
    examples: list[str] = field(default_factory=list)


@dataclass
class Example:
    file: str
    source: str
    stop: str
    rules: tuple[str, ...]
    snippet: str = ""
    type: str | None = None
    value: str | None = None
    verified_by: list[str] = field(default_factory=list)


@dataclass
class Reference:
    entries: dict[str, Entry] = field(default_factory=dict)
    examples: dict[str, Example] = field(default_factory=dict)
    version: int = 1
    translations: list[str] = field(default_factory=list)
    source_language: str = "und"
    groups: dict[str, str] = field(default_factory=dict)
    order: dict[str, int] = field(default_factory=dict)

    def lookup(self, query: str) -> Entry:
        if query in self.entries:
            return self.entries[query]
        kind, _, suffix = query.rpartition(":")
        if kind and suffix in self.entries and self.entries[suffix].kind == kind:
            return self.entries[suffix]
        matches = [
            key
            for key, e in self.entries.items()
            if (not kind or e.kind == kind) and (e.name == suffix or e.name.endswith("." + suffix))
        ]
        if not matches:
            raise ValueError(f"unknown public name: {query}")
        if len(matches) > 1:
            raise ValueError(f"ambiguous name {query}: {', '.join(matches)}")
        return self.entries[matches[0]]

    def key(self, entry: Entry) -> str:
        return entry.name if entry.name in self.entries else f"{entry.kind}:{entry.name}"

    def parent(self, name: str) -> Entry | None:
        if not name:
            return None
        return self.entries.get(name) or next(
            (
                item
                for item in self.entries.values()
                if item.name == name and item.kind in {"module", "case", "type"}
            ),
            None,
        )

    def members(self, name: str) -> list[Entry]:
        children = [e for e in self.entries.values() if e.name.rpartition(".")[0] == name]
        return sorted(children, key=lambda e: self.order.get(self.key(e), len(self.order)))


def stdlib_files(root: Path) -> list[Path]:
    folder = root / "spec/stdlib"
    required = {folder / name for name in ("builtin.sp", "cubical.sp", "os.sp")}
    return sorted(
        required.union(
            path for path in folder.rglob("*.sp") if folder / "locales" not in path.parents
        )
    )


def markdown() -> MarkdownIt:
    return MarkdownIt("commonmark", {"html": False}).disable("image")


def _entries(path: Path, tree: dict[str, Any], errors: list[str]) -> Iterator[Entry]:
    data = path.read_bytes()
    module = path.stem
    file = relative_source(path)
    yield Entry(
        module,
        "module",
        module,
        file,
        1,
        0,
        len(data),
        tree["module"] or "",
        doc_offsets=tree.get("module_offsets", []),
    )
    # Offsets in the bridge are UTF-8 bytes. A CRLF is a single line break.
    breaks = [m.end() for m in re.finditer(rb"\r\n|[\n\r]|\xe2\x80[\xa8\xa9]", data)]
    hidden: set[str] = set()
    for decl in tree["declarations"]:
        if decl["visibility"] != "pub" or decl["name"].rpartition(".")[0] in hidden:
            if not decl["docstring"]:
                errors.append(f"missing docstring at byte {decl['start']}: {decl['name']}")
            hidden.add(decl["name"])
            continue
        line = bisect_right(breaks, decl["start"]) + 1
        item = Entry(**decl, module=module, file=file, line=line)
        item.name = f"{module}.{item.name}"
        yield item


def language_tag(tag: str) -> str:
    if not isinstance(tag, str) or not re.fullmatch(r"[A-Za-z]{2,8}(?:-[A-Za-z0-9]{1,8})*", tag):
        raise ValueError(f"invalid language tag: {tag}")
    try:
        language = Language.get(tag)
        if language.is_valid():
            return language.to_tag()
    except LanguageTagError:
        pass
    raise ValueError(f"invalid language tag: {tag}")


def _catalog(ref: Reference, directory: Path) -> None:
    path = directory / "docs.toml"
    if not path.exists():
        return
    config = tomllib.loads(path.read_text(encoding="utf-8"))
    groups = config.get("groups", {})
    if (
        type(config.get("format")) is not int
        or config["format"] != 1
        or not isinstance(groups, dict)
        or set(config) - {"format", "groups", "source_language", "translations"}
    ):
        raise ValueError("invalid docs.toml catalog")
    ref.source_language = language_tag(config.get("source_language", "und"))
    languages = config.get("translations", [])
    if not isinstance(languages, list):
        raise ValueError("invalid translation list")
    if languages and ref.source_language in {"zh", "und"}:
        raise ValueError("translations require an unambiguous source language")
    seen = {ref.source_language}
    for tag in languages:
        canonical = language_tag(tag)
        if canonical in seen or canonical in {"zh", "und"}:
            raise ValueError(f"duplicate or ambiguous language: {tag}")
        seen.add(canonical)
        ref.translations.append(canonical)
    for key, group in groups.items():
        if (
            not re.fullmatch(r"[a-z][a-z0-9_]*", key)
            or not isinstance(group, dict)
            or set(group) != {"title", "members"}
            or not isinstance(group.get("members"), list)
        ):
            raise ValueError(f"invalid members in group {key}")
        title = group.get("title")
        if not isinstance(title, str) or not title.strip():
            raise ValueError(f"missing group title: {key}")
        ref.groups[key] = title
        for member in group["members"]:
            if not isinstance(member, str) or member not in ref.entries:
                raise ValueError(f"unknown public group member: {member}")
            if member in ref.order:
                raise ValueError(f"duplicate group member: {member}")
            ref.order[member] = len(ref.order)
            ref.entries[member].group_id = key
    for entry in ref.entries.values():
        parent = ref.parent(entry.name.rpartition(".")[0])
        if parent and not entry.group_id:
            entry.group_id = parent.group_id
        if entry.group_id:
            entry.group = ref.groups[entry.group_id]


def _public_entries(
    path: Path, tree: dict[str, Any], errors: list[str]
) -> Iterator[tuple[str, Entry]]:
    # Container and instance members occupy separate namespaces. Only a signature
    # and one matching definition can occupy the same slot.
    names: dict[str, dict[bool, Entry]] = defaultdict(dict)
    for item in _entries(path, tree, errors):
        slots = names[item.name]
        instance = item.kind in {"field", "property", "method"}
        other = slots.get(instance)
        if other is None:
            slots[instance] = item
            continue
        declaration, body = (other, item) if item.definition else (item, other)
        if (
            item.kind != other.kind
            or item.kind not in {"fn", "static"}
            or declaration.definition
            or not body.definition
            or declaration.origin
            or body.origin
            or declaration.tokens != body.tokens
        ):
            errors.append(f"duplicate public name: {item.name} at lines {other.line}, {item.line}")
            continue
        for field_name in ("docstring", "doc_offsets", "since", "deprecated", "examples"):
            value = getattr(body, field_name)
            if not value:
                continue
            if getattr(declaration, field_name):
                errors.append(
                    f"duplicate {field_name}: {item.name} at lines {other.line}, {item.line}"
                )
            else:
                setattr(declaration, field_name, value)
        declaration.definition = True
        slots[instance] = declaration
    for name, slots in names.items():
        for item in slots.values():
            yield (name if len(slots) == 1 else f"{item.kind}:{name}"), item


def read_reference(
    paths: list[Path], cases: list[CaseSpec]
) -> tuple[Reference, dict[Path, list[str]]]:
    ref = Reference()
    problems: dict[Path, list[str]] = defaultdict(list)
    fences: list[tuple[Path, str, str, list[int]]] = []
    examples: dict[str, list[tuple[Path, str]]] = defaultdict(list)
    parser = markdown()
    results = parse_batch((path, "documentation") for path in paths)
    for path, result in zip(paths, results, strict=True):
        if not result.accepted:
            problems[path].append(result.stderr.strip() or "rejected")
            continue
        tree = result.tree
        for error in tree.get("errors", []):
            problems[path].append(f"{error['message']} at byte {error['start']}")
        errors = []
        for name, entry in _public_entries(path, tree, errors):
            if name in ref.entries:
                problems[path].append(f"duplicate public name: {name}")
            ref.entries[name] = entry
            if not entry.docstring:
                message = "missing module docstring"
                if entry.signature:
                    head = entry.signature.splitlines()[0]
                    message = f"missing docstring at byte {entry.start}: {head}"
                problems[path].append(message)
                continue
            for token in parser.parse(entry.docstring):
                if token.type == "fence" and token.info.strip() == "spore":
                    start = token.map[0] + 1 if token.map else 0
                    fences.append((path, name, token.content, entry.doc_offsets[start:]))
            for key in entry.examples:
                examples[key].append((path, name))
        if errors:
            problems[path].extend(errors)

    if paths:
        try:
            _catalog(ref, paths[0].parent)
        except ValueError as error:
            problems[paths[0]].append(f"docs.toml: {error}")
    results = parse_batch((source, "recognize") for _, _, source, _ in fences)
    for (path, name, source, offsets), result in zip(fences, results, strict=True):
        if not result.accepted or not source.strip():
            match = re.search(r"Line (\d+), col (\d+)", result.stderr)
            position = ""
            if match and 0 < int(match[1]) <= len(offsets):
                line = int(match[1]) - 1
                position = f" at source line starting at byte {offsets[line]}"
            problems[path].append(f"{name}: invalid spore fence{position}: {result.stderr.strip()}")
    sources = {path.stem: path for path in paths}
    for entry in ref.entries.values():
        seen = {entry.name}
        target = entry.target
        while target:
            if target in seen or target not in ref.entries:
                problems[sources[entry.module]].append(
                    f"{entry.name}: unresolved re-export {target}"
                )
                break
            seen.add(target)
            entry.target = target
            target = ref.entries[target].target

    selected = {key.partition("#")[0] for key in examples}
    programs = [
        case
        for case in cases
        if case.id in selected and case.stop in {"static/accept", "static/reject", "dynamic/ok"}
    ]
    parsed = parse_batch((case.sources[0], "bindings") for case in programs)
    index = {c.id: (c, result) for c, result in zip(programs, parsed, strict=True)}
    for key, owners in examples.items():
        case_id, _, binding = key.partition("#")
        try:
            if case_id not in index or key.endswith("#"):
                raise ValueError("unknown or unsupported example")
            ref.examples[key] = _example(*index[case_id], binding)
        except ValueError as error:
            for owner, name in owners:
                problems[owner].append(f"{name}: {key}: {error}")
    return ref, dict(problems)


def _example(case: CaseSpec, result: OhmResult, binding: str) -> Example:
    if not result.accepted:
        raise ValueError(result.stderr)
    path = case.sources[0]
    data = path.read_bytes()
    example = Example(relative_source(path), data.decode(), case.stop, case.rules)
    if not binding and not case.bindings:
        return example
    expected = next((item for item in case.bindings if item.name == binding), None)
    matches = [item for item in result.tree if item["name"] == binding]
    if not expected or len(matches) != 1:
        raise ValueError("expected #binding in both case and source")
    item = matches[0]
    example.snippet = data[item["start"] : item["end"]].decode()
    example.type, example.value = expected.type_name, expected.value
    return example


def attach_evidence(ref: Reference, cases: list[CaseSpec]) -> None:
    """Credit only a passing observation at the requested stop and binding."""
    index = {case.id: case for case in cases}
    linked = {key.partition("#")[0] for key in ref.examples}
    for verdict in iter_evidence_verdicts(list_evidence_files(), cases=cases):
        obs = verdict.observation
        if verdict.status == "fail" and verdict.case_id in linked:
            raise ValueError(f"{verdict.case_id}: conflicting evidence: {verdict.detail}")
        if verdict.status != "pass" or obs is None:
            continue
        case = index[verdict.case_id]
        if verdict.layer != case.layer:
            continue
        key = case.id
        if case.bindings:
            default = case.bindings[0].name if len(case.bindings) == 1 else None
            key += f"#{obs.observed.get('binding', default)}"
        if key in ref.examples:
            checker = f"{obs.checker_name}@{obs.checker_revision}"
            if checker not in ref.examples[key].verified_by:
                ref.examples[key].verified_by.append(checker)

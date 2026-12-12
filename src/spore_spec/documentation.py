"""The public reference shared by spec checks, terminal lookup and offline readers."""

from __future__ import annotations

import re
from bisect import bisect_right
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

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
    signature: str = ""
    visibility: str = "pub"
    origin: str | None = None
    target: str | None = None
    group: str | None = None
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

    def lookup(self, query: str) -> Entry:
        if query in self.entries:
            return self.entries[query]
        matches = [name for name in self.entries if name.endswith("." + query)]
        if not matches:
            raise ValueError(f"unknown public name: {query}")
        if len(matches) > 1:
            raise ValueError(f"ambiguous name {query}: {', '.join(matches)}")
        return self.entries[matches[0]]

    def members(self, name: str) -> list[Entry]:
        return [item for item in self.entries.values() if item.name.rpartition(".")[0] == name]


def stdlib_files(root: Path) -> list[Path]:
    folder = root / "spec/stdlib"
    required = {folder / name for name in ("builtin.sp", "cubical.sp", "os.sp")}
    return sorted(required.union(folder.rglob("*.sp")))


def markdown() -> MarkdownIt:
    return MarkdownIt("commonmark", {"html": False}).disable("image")


def _entries(path: Path, tree: dict[str, Any]) -> Iterator[Entry]:
    data = path.read_bytes()
    module = path.stem
    file = relative_source(path)
    yield Entry(module, "module", module, file, 1, 0, len(data), tree["module"] or "")
    # Offsets in the bridge are UTF-8 bytes. A CRLF is a single line break.
    breaks = [m.end() for m in re.finditer(rb"\r\n|[\n\r]|\xe2\x80[\xa8\xa9]", data)]
    for decl in tree["declarations"]:
        line = bisect_right(breaks, decl["start"]) + 1
        item = Entry(**decl, module=module, file=file, line=line)
        item.name = f"{module}.{item.name}"
        yield item


def read_reference(
    paths: list[Path], cases: list[CaseSpec]
) -> tuple[Reference, dict[Path, list[str]]]:
    ref = Reference()
    problems: dict[Path, list[str]] = defaultdict(list)
    fences: list[tuple[Path, str, str]] = []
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
        for entry in _entries(path, tree):
            name = entry.name
            if name in ref.entries:
                problems[path].append(f"duplicate public name: {name}")
            ref.entries[name] = entry
            parent = ref.entries.get(name.rpartition(".")[0])
            if parent and not entry.group:
                entry.group = parent.group
            if not entry.docstring:
                message = "missing module docstring"
                if entry.signature:
                    head = entry.signature.splitlines()[0]
                    message = f"missing docstring at byte {entry.start}: {head}"
                problems[path].append(message)
                continue
            for token in parser.parse(entry.docstring):
                if token.type == "fence" and token.info.strip() == "spore":
                    fences.append((path, name, token.content))
            for key in entry.examples:
                examples[key].append((path, name))

    results = parse_batch((source, "recognize") for _, _, source in fences)
    for (path, name, source), result in zip(fences, results, strict=True):
        if not result.accepted or not source.strip():
            problems[path].append(f"{name}: invalid spore fence: {result.stderr.strip()}")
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

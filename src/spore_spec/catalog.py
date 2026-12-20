from __future__ import annotations

import hashlib
import re
import tomllib
from functools import cache
from pathlib import Path
from typing import Any

from spore_spec import paths
from spore_spec.models import (
    REQUIREMENTS,
    Binding,
    CaseLoadError,
    CaseSpec,
    Layer,
    Requirement,
    Rule,
    Stop,
)

type RuleIndex = dict[str, Rule]

_RULE_PREFIX: dict[Layer, str] = {"syntax": "G", "static": "S", "dynamic": "D", "contract": "C"}
_RULE_FIELDS = {"id", "layer", "status", "summary", "doc"}
_SUMMARY_LIMIT = 160
_HEADING = re.compile(r"^#{1,6}[ \t]+(.+?)[ \t]*$", re.MULTILINE)

_PROGRAM_STOPS: tuple[Stop, ...] = (
    "static/reject",
    "static/accept",
    "dynamic/ok",
)
_PROGRAM_FIELDS = {
    "id",
    "rules",
    "binding",
    "choice",
    "allowed",
    "consistency",
    "requirement",
    "context",
}
_CONTEXT_KEYS = {"standard_module", "user_module"}
_STRUCTURE_FIELDS = {"id", "left", "right", "same", "rules", "sources"}


def digest_files(files: tuple[Path, ...]) -> str:
    hasher = hashlib.sha256()
    for path in files:
        hasher.update(path.read_bytes())
        hasher.update(b"\0")
    return hasher.hexdigest()


def grammar_digest(grammar: Path | None = None) -> str:
    target = paths.GRAMMAR_FILE if grammar is None else grammar
    return hashlib.sha256(target.read_bytes()).hexdigest()


def relative_source(path: Path) -> str:
    try:
        return path.resolve().relative_to(paths.ROOT).as_posix()
    except ValueError:
        return path.as_posix()


@cache
def heading_anchors(path: Path) -> frozenset[str]:
    """GitHub-style anchors of the Markdown headings in one file."""
    text = path.read_text(encoding="utf-8")
    return frozenset(
        re.sub(r"[^\w\- ]", "", heading.lower()).replace(" ", "-")
        for heading in _HEADING.findall(text)
    )


def _check_rule_text(target: Path, rule_id: str, summary: object, doc: object) -> None:
    if (
        not isinstance(summary, str)
        or not summary.strip()
        or "\n" in summary
        or len(summary) > _SUMMARY_LIMIT
    ):
        raise CaseLoadError(
            f"{target}: {rule_id} needs a one-line summary of at most {_SUMMARY_LIMIT} characters"
        )
    if not isinstance(doc, str) or doc.count("#") != 1:
        raise CaseLoadError(f"{target}: {rule_id} doc must be a repository path#anchor")
    file, anchor = doc.split("#")
    source = paths.ROOT / file
    if not file.endswith(".md") or not source.is_file():
        raise CaseLoadError(f"{target}: {rule_id} doc file {file!r} does not exist")
    if anchor not in heading_anchors(source):
        raise CaseLoadError(f"{target}: {rule_id} doc anchor {doc!r} does not exist")


def load_rules(path: Path | None = None) -> RuleIndex:
    target = paths.RULES_FILE if path is None else path
    data = tomllib.loads(target.read_text(encoding="utf-8"))
    rules: RuleIndex = {}
    entries = data.get("rule")
    if not isinstance(entries, list) or not entries:
        raise CaseLoadError(f"{target}: expected a non-empty [[rule]] list")
    for item in entries:
        if not isinstance(item, dict) or item.keys() != _RULE_FIELDS:
            raise CaseLoadError(
                f"{target}: expected id, layer, status, summary and doc for each rule"
            )
        rule_id = item["id"]
        layer: Layer = item["layer"]
        status = item["status"]
        if not isinstance(layer, str) or layer not in _RULE_PREFIX:
            raise CaseLoadError(f"{target}: unknown rule layer {layer!r}")
        if (
            not isinstance(rule_id, str)
            or not rule_id.startswith(f"{_RULE_PREFIX[layer]}-")
            or not rule_id[2:].strip()
        ):
            raise CaseLoadError(f"{target}: invalid rule id {rule_id!r} for {layer}")
        if status not in ("checked", "documented"):
            raise CaseLoadError(f"{target}: unknown status {status!r} for {rule_id}")
        if rule_id in rules:
            raise CaseLoadError(f"duplicate rule {rule_id}")
        _check_rule_text(target, rule_id, item["summary"], item["doc"])
        rules[rule_id] = Rule(
            id=rule_id, layer=layer, status=status, summary=item["summary"], doc=item["doc"]
        )
    return rules


def inspect_cases(
    root: Path | None = None, rules: RuleIndex | None = None
) -> tuple[list[CaseSpec], list[tuple[str, str]]]:
    base = paths.CASES_DIR if root is None else root
    index = rules if rules is not None else load_rules()
    cases: list[CaseSpec] = []
    problems: list[tuple[str, str]] = []
    syntax = base / "syntax"
    accept = syntax / "accept"
    if accept.is_dir():
        for path in sorted(accept.glob("*.sp")):
            cases.append(CaseSpec(id=path.stem, stop="syntax/accept", sources=(path.resolve(),)))
        for path in sorted(accept.glob("*.cst.json")):
            source = path.with_name(f"{path.name.removesuffix('.cst.json')}.sp")
            if not source.is_file():
                problems.append((path.name, f"orphan CST golden {path.name}"))
    reject = syntax / "reject"
    if reject.is_dir():
        for path in sorted(reject.glob("*.sp")):
            cases.append(CaseSpec(id=path.stem, stop="syntax/reject", sources=(path.resolve(),)))
    structure = syntax / "structure"
    if structure.is_dir():
        referenced: set[Path] = set()
        for path in sorted(structure.glob("*.toml")):
            try:
                spec = _load_structure(path, index)
            except (CaseLoadError, tomllib.TOMLDecodeError) as error:
                problems.append((path.stem, str(error)))
                continue
            cases.append(spec)
            referenced.update(source.resolve() for source in spec.sources)
        for path in sorted(structure.glob("*.sp")):
            if path.resolve() not in referenced:
                problems.append((path.stem, f"orphan structure source {path.name}"))
    for stop in _PROGRAM_STOPS:
        directory = base.joinpath(*stop.split("/"))
        if not directory.is_dir():
            continue
        stems = {path.stem for path in directory.glob("*.sp")}
        for path in sorted(directory.glob("*.sp")):
            toml_path = path.with_suffix(".toml")
            if not toml_path.is_file():
                problems.append((path.stem, f"missing case toml {toml_path.name}"))
                continue
            try:
                cases.append(_load_program(toml_path, stop, path.resolve(), index))
            except (CaseLoadError, tomllib.TOMLDecodeError) as error:
                problems.append((path.stem, str(error)))
        for path in sorted(directory.glob("*.toml")):
            if path.stem not in stems:
                problems.append((path.stem, f"orphan case toml {path.name}"))
    for name in ("programs", "contracts", "dynamic/fail"):
        folder = base / name
        if folder.is_dir() and any(folder.iterdir()):
            problems.append((name, f"{name}/ is not a case directory"))
    for layer in ("static", "dynamic"):
        folder = base / layer
        if not folder.is_dir():
            continue
        loose = [*folder.glob("*.toml"), *folder.glob("*.sp")]
        for path in sorted(loose):
            problems.append((path.name, f"case file must live under {layer}/<result>/"))
    seen: dict[str, str] = {}
    for spec in cases:
        if spec.id in seen:
            problems.append((spec.id, f"duplicate case id {spec.id}"))
        seen[spec.id] = spec.id
        for source in spec.sources:
            if not source.is_file():
                problems.append((spec.id, f"missing source {source}"))
    return cases, problems


def load_cases(root: Path | None = None, rules: RuleIndex | None = None) -> list[CaseSpec]:
    cases, problems = inspect_cases(root, rules)
    if problems:
        raise CaseLoadError("; ".join(detail for _, detail in problems))
    return cases


def claims_for(spec: CaseSpec) -> list[dict[str, Any]]:
    if spec.stop == "syntax/structure":
        return [{"layer": "syntax", "kind": "structure"}]
    if spec.stop == "syntax/reject":
        return [{"layer": "syntax", "kind": "accept", "expect": "reject"}]
    if spec.stop == "syntax/accept":
        return [{"layer": "syntax", "kind": "accept", "expect": "accept"}]
    claims: list[dict[str, Any]] = [{"layer": "syntax", "kind": "accept", "expect": "accept"}]
    if spec.stop == "static/reject":
        claims.append({"layer": "static", "kind": "accept", "expect": "reject"})
    elif spec.stop == "static/accept":
        if spec.bindings:
            claims.extend(
                {"layer": "static", "kind": "type", "binding": item.name} for item in spec.bindings
            )
        else:
            claims.append({"layer": "static", "kind": "accept", "expect": "accept"})
    elif spec.stop == "dynamic/ok":
        claims.extend(
            {"layer": "static", "kind": "type", "binding": item.name}
            for item in spec.bindings
            if item.type_name is not None
        )
        claims.extend(
            {"layer": "dynamic", "kind": "value", "binding": item.name} for item in spec.bindings
        )
    if spec.choice is not None:
        claims.append({"layer": "contract", "kind": "choice", "choice": spec.choice})
    return claims


def catalog_entry(spec: CaseSpec, *, grammar_sha: str | None = None) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "id": spec.id,
        "stop": spec.stop,
        "layer": spec.layer,
        "sources": [relative_source(path) for path in spec.sources],
        "claims": claims_for(spec),
        "source_sha256": digest_files(spec.sources),
        "grammar_sha256": grammar_digest() if grammar_sha is None else grammar_sha,
    }
    if spec.context:
        entry["context"] = dict(spec.context)
    return entry


def case_catalog(cases: list[CaseSpec] | None = None) -> dict[str, Any]:
    specs = cases if cases is not None else load_cases()
    grammar_sha = grammar_digest()
    return {
        "grammar_sha256": grammar_sha,
        "cases": [catalog_entry(spec, grammar_sha=grammar_sha) for spec in specs],
    }


def _load_structure(path: Path, rules: RuleIndex) -> CaseSpec:
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    _unknown(path, data, _STRUCTURE_FIELDS)
    cited = _rules(path, data, rules)
    parent = path.parent
    if "sources" in data:
        raw_sources = data["sources"]
        if (
            not isinstance(raw_sources, list)
            or len(raw_sources) != 2
            or not all(isinstance(item, str) and item for item in raw_sources)
            or "left" in data
            or "right" in data
            or "same" not in data
        ):
            raise CaseLoadError(f"{path}: structure sources must be a pair with same")
        sources = tuple((parent / name).resolve() for name in raw_sources)
    else:
        left = data.get("left")
        right = data.get("right")
        if (
            not isinstance(left, str)
            or not left
            or not isinstance(right, str)
            or not right
            or "same" not in data
        ):
            raise CaseLoadError(f"{path}: structure case needs left, right, and same")
        sources = ((parent / left).resolve(), (parent / right).resolve())
    if not isinstance(data["same"], bool):
        raise CaseLoadError(f"{path}: structure same must be a boolean")
    return CaseSpec(
        id=str(data.get("id", path.stem)),
        stop="syntax/structure",
        sources=sources,
        rules=cited,
        same=data["same"],
    )


def _load_program(path: Path, stop: Stop, source: Path, rules: RuleIndex) -> CaseSpec:
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    _unknown(path, data, _PROGRAM_FIELDS)
    bindings = _bindings(path, data.get("binding", []))
    choice = data.get("choice")
    if stop == "static/reject" and bindings:
        raise CaseLoadError(f"{path}: static reject cannot declare bindings")
    if stop == "static/accept" and any(item.type_name is None for item in bindings):
        raise CaseLoadError(f"{path}: static accept binding needs a type")
    valued = any(item.value is not None for item in bindings)
    if stop == "static/accept" and valued:
        raise CaseLoadError(f"{path}: value belongs on a dynamic/ok case")
    if stop == "dynamic/ok" and (
        not bindings or any(item.value is None or item.type_name is None for item in bindings)
    ):
        raise CaseLoadError(f"{path}: dynamic ok binding needs type and value")
    cited = _rules(path, data, rules)
    if choice is not None and (choice not in cited or rules[choice].layer != "contract"):
        raise CaseLoadError(f"{path}: choice must cite a registered contract rule")
    raw_requirement = data.get("requirement", "must")
    if not isinstance(raw_requirement, str) or raw_requirement not in REQUIREMENTS:
        raise CaseLoadError(f"{path}: unknown requirement {raw_requirement!r}")
    requirement: Requirement = raw_requirement
    raw_allowed = data.get("allowed", [])
    if not isinstance(raw_allowed, list):
        raise CaseLoadError(f"{path}: allowed must be a list")
    allowed = tuple(str(item) for item in raw_allowed)
    if requirement == "may" and not allowed:
        raise CaseLoadError(f"{path}: may requirement needs allowed outcomes")
    if requirement == "implementation-defined" and choice is None:
        raise CaseLoadError(f"{path}: implementation-defined requirement needs choice")
    context = _context(path, data.get("context"))
    return CaseSpec(
        id=str(data.get("id", path.stem)),
        stop=stop,
        sources=(source,),
        requirement=requirement,
        rules=cited,
        bindings=bindings,
        allowed=allowed,
        choice=None if choice is None else str(choice),
        consistency=None if data.get("consistency") is None else str(data["consistency"]),
        context=context,
    )


def _context(path: Path, raw: object) -> tuple[tuple[str, str], ...]:
    if raw is None:
        return ()
    if not isinstance(raw, dict):
        raise CaseLoadError(f"{path}: context must be a table")
    extra = sorted(set(raw) - _CONTEXT_KEYS)
    if extra:
        raise CaseLoadError(f"{path}: unknown context fields {', '.join(extra)}")
    if len(raw) != 1:
        raise CaseLoadError(f"{path}: context needs exactly one of standard_module or user_module")
    key, value = next(iter(raw.items()))
    if not isinstance(value, str) or not value.strip():
        raise CaseLoadError(f"{path}: context {key} must be a non-empty string")
    return ((key, value),)


def _bindings(path: Path, raw: object) -> tuple[Binding, ...]:
    if not isinstance(raw, list):
        raise CaseLoadError(f"{path}: binding must be a table array")
    found: list[Binding] = []
    seen: set[str] = set()
    for item in raw:
        if not isinstance(item, dict) or "name" not in item:
            raise CaseLoadError(f"{path}: binding needs a name")
        name = str(item["name"])
        if name in seen:
            raise CaseLoadError(f"{path}: duplicate binding {name}")
        seen.add(name)
        extra_binding = sorted(set(item) - {"name", "type", "value"})
        if extra_binding:
            raise CaseLoadError(f"{path}: unknown binding fields {', '.join(extra_binding)}")
        found.append(
            Binding(
                name=name,
                type_name=None if item.get("type") is None else str(item["type"]),
                value=None if item.get("value") is None else str(item["value"]),
            )
        )
    return tuple(found)


def _rules(path: Path, data: dict[str, Any], rules: RuleIndex) -> tuple[str, ...]:
    raw = data.get("rules", [])
    if not isinstance(raw, list) or not all(isinstance(item, str) for item in raw):
        raise CaseLoadError(f"{path}: rules must be a list of rule ids")
    seen: set[str] = set()
    duplicates: list[str] = []
    for item in raw:
        if item in seen and item not in duplicates:
            duplicates.append(item)
        seen.add(item)
    if duplicates:
        raise CaseLoadError(f"{path}: duplicate rules {', '.join(duplicates)}")
    cited = tuple(raw)
    missing = [item for item in cited if item not in rules]
    if missing:
        raise CaseLoadError(f"{path}: unknown rules {', '.join(missing)}")
    return cited


def _unknown(path: Path, data: dict[str, Any], allowed: set[str]) -> None:
    extra = sorted(set(data) - allowed)
    if extra:
        raise CaseLoadError(f"{path}: unknown fields {', '.join(extra)}")

from __future__ import annotations

import difflib
import json
import re
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from spore_spec.catalog import inspect_cases
from spore_spec.documentation import read_reference
from spore_spec.localization import Library
from spore_spec.models import CaseSpec, VerdictStatus
from spore_spec.ohm import OhmError, OhmResult, ParseMode, parse_batch


@dataclass(frozen=True, slots=True)
class CheckItem:
    name: str
    status: VerdictStatus
    detail: str = ""
    word: str = "ok"


def cst_golden(path: Path) -> Path:
    return path.with_name(f"{path.stem}.cst.json")


def dump_tree(tree: object) -> str:
    return json.dumps(tree, indent=2, ensure_ascii=False) + "\n"


def _case_mode(spec: CaseSpec) -> ParseMode:
    if spec.stop == "syntax/structure":
        return "shape"
    if spec.stop == "syntax/accept":
        return "cst"
    return "recognize"


def iter_case_items(specs: list[CaseSpec], *, write: bool = False) -> Iterator[CheckItem]:
    requests = [(path, _case_mode(spec)) for spec in specs for path in spec.sources]
    unique = dict.fromkeys(requests)
    results = dict(zip(unique, parse_batch(unique), strict=True))
    for spec in specs:
        mode = _case_mode(spec)
        parsed = [results[path, mode] for path in spec.sources]
        if mode == "shape":
            yield _check_structure(spec, parsed)
        elif mode == "cst":
            yield _check_accept(spec, parsed[0], write=write)
        else:
            yield _check_match(spec, parsed, accept=spec.stop != "syntax/reject")


def check_spec_grammar(spec: CaseSpec, *, write: bool = False) -> CheckItem:
    return next(iter_case_items([spec], write=write))


def iter_shape_items() -> tuple[list[CheckItem], list[CaseSpec]]:
    specs, problems = inspect_cases()
    items = [CheckItem(name, "fail", detail, "fail") for name, detail in problems]
    return items, specs


def iter_header_items(sources: list[tuple[Path, str]]) -> Iterator[CheckItem]:
    """Check declaration judgments separately from grammar and implementation observations."""
    parsed = parse_batch((path, "headers") for path, _ in sources)
    for (path, expected), result in zip(sources, parsed, strict=True):
        if not result.accepted:
            yield CheckItem(path.name, "fail", result.stderr.strip(), "syntax error")
            continue
        try:
            status = result.tree["status"]
            if status not in ("ok", "rejected", "unknown"):
                raise ValueError(f"unexpected header status {status!r}")
            messages = [
                f"{d['code']} [{d['start']}, {d['end']}) {d['message']}"
                for d in result.tree["diagnostics"]
            ]
        except (KeyError, TypeError, ValueError) as error:
            raise OhmError(f"invalid header result for {path}: {error}") from error
        matched = status != "rejected" if expected == "not_rejected" else status == expected
        if matched:
            yield CheckItem(path.name, "pass", "\n".join(messages), status)
        else:
            detail = "\n".join([f"expected {expected}, got {status}", *messages])
            yield CheckItem(path.name, "fail", detail, status)


def iter_binding_items(specs: list[CaseSpec]) -> Iterator[CheckItem]:
    """Verify that every expected [[binding]] exists as a top-level fn or static in its source."""
    targets = [spec for spec in specs if spec.bindings]
    parsed = parse_batch((spec.sources[0], "bindings") for spec in targets)
    for spec, result in zip(targets, parsed, strict=True):
        if not result.accepted:
            yield CheckItem(spec.id, "fail", result.stderr.strip(), "syntax error")
            continue
        found = {item["name"] for item in result.tree}
        missing = [binding.name for binding in spec.bindings if binding.name not in found]
        if missing:
            yield CheckItem(
                spec.id,
                "fail",
                f"missing top-level bindings in {spec.sources[0].name}: {', '.join(missing)}",
                "missing binding",
            )
        else:
            yield CheckItem(spec.id, "pass", word="bindings")


def iter_stdlib_items(paths: list[Path], cases: list[CaseSpec]) -> Iterator[CheckItem]:
    ref, problems = read_reference(paths, cases)
    if paths and not problems:
        by_module = {path.stem: path for path in paths}
        library = Library(ref, paths[0].parent)
        for language, catalog in library.catalogs.items():
            for err in catalog.errors:
                module = err.partition(".")[0]
                target = by_module.get(module, paths[0])
                problems.setdefault(target, []).append(f"{language}: {err}")
            for key, row in catalog.records.items():
                if row.status != "invalid":
                    continue
                material = library.materials.get(key)
                target = by_module.get(material.module, paths[0]) if material else paths[0]
                problems.setdefault(target, []).append(f"{language}: {key}: {row.reason}")
    for path in paths:
        if path in problems:
            yield CheckItem(path.name, "fail", "\n".join(problems[path]), "documentation")
        else:
            yield CheckItem(path.name, "pass", word="accept")


def iter_module_items(paths: list[Path]) -> Iterator[CheckItem]:
    parsed = parse_batch((path, "recognize") for path in paths)
    for path, result in zip(paths, parsed, strict=True):
        if result.accepted:
            yield CheckItem(path.name, "pass", word="accept")
        else:
            yield CheckItem(path.name, "fail", result.stderr.strip() or "rejected", "reject")


iter_example_items = iter_module_items


def guide_sources(path: Path) -> list[str]:
    """Only complete Spore modules use spore fences; notation uses text fences."""
    return re.findall(r"^```spore\n(.*?)^```[ \t]*$", path.read_text(encoding="utf-8"), re.M | re.S)


def iter_guide_items(sources: list[str]) -> Iterator[CheckItem]:
    parsed = parse_batch((source, "recognize") for source in sources)
    for index, result in enumerate(parsed, 1):
        yield CheckItem(
            f"guide-{index}.sp",
            "pass" if result.accepted else "fail",
            result.stderr.strip(),
            "accept" if result.accepted else "reject",
        )


def _check_match(spec: CaseSpec, results: list[OhmResult], *, accept: bool) -> CheckItem:
    expected = "accept" if accept else "reject"
    details: list[str] = []
    for source, result in zip(spec.sources, results, strict=True):
        if result.accepted != accept:
            seen = "accept" if result.accepted else "reject"
            details.append(f"{source.name}: ohm {seen}, expected {expected}")
    if details:
        return CheckItem(spec.id, "fail", "; ".join(details), "fail")
    return CheckItem(spec.id, "pass", "", expected)


def _check_accept(spec: CaseSpec, result: OhmResult, *, write: bool) -> CheckItem:
    source = spec.sources[0]
    if not result.accepted:
        return CheckItem(
            spec.id,
            "fail",
            result.stderr.strip() or f"{source.name}: ohm reject, expected accept",
            "reject",
        )
    golden = cst_golden(source)
    dumped = dump_tree(result.tree)
    if write:
        golden.write_text(dumped, encoding="utf-8")
        return CheckItem(spec.id, "pass", "", "wrote")
    if not golden.is_file():
        return CheckItem(spec.id, "fail", f"missing CST golden {golden.name}", "fail")
    try:
        expected = json.loads(golden.read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        return CheckItem(spec.id, "fail", f"invalid CST golden {golden.name}: {error}", "fail")
    if result.tree == expected:
        return CheckItem(spec.id, "pass", "", "cst")
    diff = "\n".join(
        difflib.unified_diff(
            dump_tree(expected).splitlines(),
            dumped.splitlines(),
            fromfile=golden.name,
            tofile=source.name,
            lineterm="",
            n=1,
        )
    )
    return CheckItem(spec.id, "fail", diff or "CST mismatch", "fail")


def _check_structure(spec: CaseSpec, results: list[OhmResult]) -> CheckItem:
    got = []
    for source, result in zip(spec.sources, results, strict=True):
        if not result.accepted:
            return CheckItem(
                spec.id,
                "fail",
                result.stderr.strip() or f"{source.name}: ohm reject, expected accept",
                "reject",
            )
        got.append(result.tree)
    same = got[0] == got[1]
    if same == spec.same:
        return CheckItem(spec.id, "pass", "", "same" if same else "diff")
    return CheckItem(
        spec.id,
        "fail",
        f"shape same={same}, expected {spec.same}",
        "fail",
    )

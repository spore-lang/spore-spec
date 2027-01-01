from __future__ import annotations

import difflib
import json
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from spore_spec.catalog import inspect_cases
from spore_spec.models import CaseSpec, VerdictStatus
from spore_spec.ohm import OhmError, OhmResult, ParseMode, parse_batch

type HeaderExpectation = Literal["ok", "rejected", "not_rejected", "consistent"]

HEADER_DIAGNOSTIC_RULES: dict[str, frozenset[str]] = {
    "E_AS_AMBIGUOUS": frozenset({"S-interpretation"}),
    "E_AS_BODY": frozenset({"S-interpretation"}),
    "E_AS_TARGET": frozenset({"S-interpretation"}),
    "E_AWAIT_SCOPE": frozenset({"S-task"}),
    "E_AXIOM_PURITY": frozenset({"S-axiom", "S-purity"}),
    "E_CASES_DUPLICATE": frozenset({"S-inductive"}),
    "E_ERASED_PARAMETER": frozenset({"S-erased-parameter"}),
    "E_GUARD_FALLTHROUGH": frozenset({"S-control-exit"}),
    "E_HEADER_ARITY": frozenset({"S-generic-placement", "S-index"}),
    "E_HEADER_BOUND": frozenset({"S-where", "S-parameter-constraints", "S-record-projection"}),
    "E_HEADER_DUPLICATE": frozenset(
        {"S-field-unique", "S-static-unique", "S-relation-completeness"}
    ),
    "E_HEADER_LEVEL": frozenset({"S-where", "S-universe"}),
    "E_HEADER_MEMBERSHIP": frozenset({"S-membership-assertion", "S-where"}),
    "E_INSTANCE_SCOPE": frozenset({"S-static-capture", "S-receiver-scope", "S-default-match"}),
    "E_MATCH_BINDING": frozenset({"S-default-match"}),
    "E_MATCH_DUPLICATE": frozenset({"S-default-match"}),
    "E_MATCH_HEAD": frozenset({"S-default-match"}),
    "E_MATCH_OVERRIDE": frozenset({"S-default-match"}),
    "E_MEMBER_FIXED": frozenset({"S-member-defaults", "S-member-specialization"}),
    "E_MEMBER_QUALIFIER": frozenset({"S-receiver-scope", "S-associated-function"}),
    "E_OWNER_SHADOW": frozenset({"S-receiver-scope"}),
    "E_PURITY_ATOM": frozenset({"S-purity"}),
    "E_PURITY_LEVEL": frozenset({"S-purity"}),
    "E_PURITY_SORT": frozenset({"S-purity"}),
    "E_RECEIVER_SCOPE": frozenset({"S-receiver-scope", "S-axiom", "S-member-defaults"}),
    "E_RECORD_DEPENDENT": frozenset({"S-record-projection"}),
    "E_RECORD_DUPLICATE": frozenset({"S-record-projection"}),
    "E_RECORD_FIELD": frozenset({"S-record-projection"}),
    "E_RECORD_OWNER": frozenset({"S-record-projection"}),
    "E_RECORD_PATH": frozenset({"S-record-projection"}),
    "E_RECORD_RETAINED": frozenset({"S-record-projection"}),
    "E_RECORD_TARGET": frozenset({"S-record-projection"}),
    "E_RELATION_INCOMPLETE": frozenset({"S-relation-completeness", "S-where", "S-path-shadow"}),
    "E_RETURN_POSITION": frozenset({"S-control-exit"}),
    "E_RETURN_SCOPE": frozenset({"S-control-exit"}),
    "E_TYPE_UNIVERSE": frozenset({"S-type-item-membership"}),
    "E_UNREACHABLE_AFTER_EXIT": frozenset({"S-control-exit"}),
    "E_WHERE_SUBJECT": frozenset({"S-where"}),
}


@dataclass(frozen=True, slots=True)
class HeaderCheck:
    path: Path
    expected: HeaderExpectation
    rules: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class CheckItem:
    name: str
    status: VerdictStatus
    detail: str = ""
    word: str = "ok"


def cst_golden(path: Path) -> Path:
    return path.with_name(f"{path.stem}.cst.json")


def dump_tree(tree: object) -> str:
    return json.dumps(tree, separators=(",", ":"), ensure_ascii=False) + "\n"


def _format_diff_tree(tree: object) -> list[str]:
    return json.dumps(tree, indent=2, ensure_ascii=False).splitlines()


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


def _diagnostic_mismatches(
    diagnostics: list[dict[str, object]], rules: tuple[str, ...]
) -> list[str]:
    if not rules:
        return []
    declared = set(rules)
    problems: list[str] = []
    for diag in diagnostics:
        code = str(diag["code"])
        if not code.startswith("E_") or code == "E_HEADER_UNKNOWN":
            continue
        allowed = HEADER_DIAGNOSTIC_RULES.get(code)
        if allowed is None:
            problems.append(f"unmapped header diagnostic {code}")
        elif not (allowed & declared):
            problems.append(f"{code} does not match declared rules {', '.join(rules)}")
    return problems


def iter_header_items(sources: Sequence[HeaderCheck]) -> Iterator[CheckItem]:
    """Check declaration judgments separately from grammar and implementation observations."""
    parsed = parse_batch((check.path, "headers") for check in sources)
    for check, result in zip(sources, parsed, strict=True):
        if not result.accepted:
            yield CheckItem(check.path.name, "fail", result.stderr.strip(), "syntax error")
            continue
        try:
            status = result.tree["status"]
            if status not in ("ok", "rejected", "unknown"):
                raise ValueError(f"unexpected header status {status!r}")
            diagnostics = result.tree["diagnostics"]
            messages = [
                f"{d['code']} [{d['start']}, {d['end']}) {d['message']}" for d in diagnostics
            ]
        except (KeyError, TypeError, ValueError) as error:
            raise OhmError(f"invalid header result for {check.path}: {error}") from error
        if check.expected == "consistent":
            matched = True
        elif check.expected == "not_rejected":
            matched = status != "rejected"
        else:
            matched = status == check.expected
        mismatches = (
            _diagnostic_mismatches(diagnostics, check.rules) if status == "rejected" else []
        )
        if matched and not mismatches:
            yield CheckItem(check.path.name, "pass", "\n".join(messages), status)
        else:
            reasons = [] if matched else [f"expected {check.expected}, got {status}"]
            detail = "\n".join([*reasons, *mismatches, *messages])
            yield CheckItem(check.path.name, "fail", detail, status)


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


def iter_module_items(paths: list[Path]) -> Iterator[CheckItem]:
    parsed = parse_batch((path, "recognize") for path in paths)
    for path, result in zip(paths, parsed, strict=True):
        if result.accepted:
            yield CheckItem(path.name, "pass", word="accept")
        else:
            yield CheckItem(path.name, "fail", result.stderr.strip() or "rejected", "reject")


iter_example_items = iter_module_items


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
            _format_diff_tree(expected),
            _format_diff_tree(result.tree),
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

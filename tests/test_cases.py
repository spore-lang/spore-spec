from __future__ import annotations

import ast
import json
import re
import tomllib
from pathlib import Path
from typing import Any

import pytest

from spore_spec import paths
from spore_spec.catalog import case_catalog, claims_for, inspect_cases, load_cases, load_rules
from spore_spec.conformance.evidence import record_observation
from spore_spec.models import Binding, CaseLoadError, CaseSpec, Observation
from spore_spec.ohm import OhmError
from spore_spec.paths import example_files
from spore_spec.syntax import (
    HeaderCheck,
    check_spec_grammar,
    iter_binding_items,
    iter_case_items,
    iter_example_items,
    iter_header_items,
)


def test_cases_are_well_formed() -> None:
    specs, problems = inspect_cases()
    assert problems == [], problems
    assert specs


def test_iter_case_items_handles_accept_reject_and_structure(tmp_path: Path) -> None:
    ok_src = tmp_path / "ok.sp"
    ok_src.write_text("static x = 1;\n", encoding="utf-8")
    bad_src = tmp_path / "bad.sp"
    bad_src.write_text("static x = ;\n", encoding="utf-8")
    left = tmp_path / "left.sp"
    right = tmp_path / "right.sp"
    diff = tmp_path / "diff.sp"
    left.write_text("static x = (1 + 2) + 3;\n", encoding="utf-8")
    right.write_text("static x = 1 + 2 + 3;\n", encoding="utf-8")
    diff.write_text("static x = 1 + (2 + 3);\n", encoding="utf-8")

    accept_spec = CaseSpec(id="ok", stop="syntax/accept", sources=(ok_src,))
    assert check_spec_grammar(accept_spec, write=True).status == "pass"

    specs = [
        accept_spec,
        CaseSpec(id="bad", stop="syntax/reject", sources=(bad_src,)),
        CaseSpec(id="same", stop="syntax/structure", sources=(left, right), same=True),
        CaseSpec(id="diff", stop="syntax/structure", sources=(left, diff), same=False),
        CaseSpec(id="wrong-same", stop="syntax/structure", sources=(left, diff), same=True),
        CaseSpec(id="bad-struct", stop="syntax/structure", sources=(bad_src, right), same=True),
        CaseSpec(id="bad-accept", stop="syntax/accept", sources=(bad_src,)),
        CaseSpec(id="unexpected-ok", stop="syntax/reject", sources=(ok_src,)),
    ]
    items = {item.name: item for item in iter_case_items(specs)}
    assert (items["ok"].status, items["ok"].word) == ("pass", "cst")
    assert (items["bad"].status, items["bad"].word) == ("pass", "reject")
    assert (items["same"].status, items["same"].word) == ("pass", "same")
    assert (items["diff"].status, items["diff"].word) == ("pass", "diff")
    assert items["wrong-same"].status == "fail"
    assert items["bad-struct"].status == "fail"
    assert items["bad-accept"].status == "fail"
    assert items["unexpected-ok"].status == "fail"


def _find_process_exits(source: str) -> list[int]:
    tree = ast.parse(source)
    lines: list[int] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Raise) and node.exc is not None:
            target = node.exc.func if isinstance(node.exc, ast.Call) else node.exc
            if (isinstance(target, ast.Name) and target.id == "SystemExit") or (
                isinstance(target, ast.Attribute)
                and isinstance(target.value, ast.Name)
                and target.value.id == "typer"
                and target.attr == "Exit"
            ):
                lines.append(node.lineno)
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id == "sys"
            and node.func.attr == "exit"
        ):
            lines.append(node.lineno)
    return lines


def test_domain_modules_never_exit_process() -> None:
    for relative in ("src/spore_spec/models.py", "src/spore_spec/conformance/verdict.py"):
        source = (paths.ROOT / relative).read_text(encoding="utf-8")
        assert _find_process_exits(source) == [], relative
    for bad in (
        "raise SystemExit(1)",
        "raise SystemExit",
        "sys.exit(1)",
        "raise typer.Exit(1)",
        "raise typer.Exit",
    ):
        assert _find_process_exits(bad), bad
    assert _find_process_exits("raise ValueError('bad')") == []


_SCHEMA_KEYWORDS = {
    "$schema",
    "$id",
    "title",
    "description",
    "type",
    "required",
    "additionalProperties",
    "properties",
    "items",
    "minItems",
    "enum",
    "pattern",
    "minLength",
    "maxLength",
    "minProperties",
    "maxProperties",
}


def _assert_schema_supported(schema: dict[str, Any]) -> None:
    unknown = set(schema) - _SCHEMA_KEYWORDS
    assert not unknown, f"unsupported schema keywords: {sorted(unknown)}"
    if isinstance(schema.get("properties"), dict):
        for prop in schema["properties"].values():
            _assert_schema_supported(prop)
    if isinstance(schema.get("items"), dict):
        _assert_schema_supported(schema["items"])


def _matches_type(value: Any, expected: str) -> bool:
    if expected == "object":
        return isinstance(value, dict)
    if expected == "array":
        return isinstance(value, list)
    if expected == "string":
        return isinstance(value, str)
    if expected == "boolean":
        return isinstance(value, bool)
    if expected == "null":
        return value is None
    raise AssertionError(f"unsupported JSON type {expected!r}")


def _validate_schema(value: Any, schema: dict[str, Any], loc: str = "$") -> list[str]:
    errors: list[str] = []
    if "type" in schema:
        types = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(_matches_type(value, item) for item in types):
            return [f"{loc}: expected type {types}, got {type(value).__name__}"]
    if "enum" in schema and value not in schema["enum"]:
        errors.append(f"{loc}: {value!r} not in {schema['enum']!r}")
    if isinstance(value, str):
        if "minLength" in schema and len(value) < schema["minLength"]:
            errors.append(f"{loc}: shorter than {schema['minLength']}")
        if "maxLength" in schema and len(value) > schema["maxLength"]:
            errors.append(f"{loc}: longer than {schema['maxLength']}")
        if "pattern" in schema and re.search(schema["pattern"], value) is None:
            errors.append(f"{loc}: {value!r} does not match {schema['pattern']!r}")
    elif isinstance(value, list):
        if "minItems" in schema and len(value) < schema["minItems"]:
            errors.append(f"{loc}: fewer than {schema['minItems']} items")
        if "items" in schema:
            for index, item in enumerate(value):
                errors.extend(_validate_schema(item, schema["items"], f"{loc}[{index}]"))
    elif isinstance(value, dict):
        for key in schema.get("required", ()):
            if key not in value:
                errors.append(f"{loc}: missing required key {key!r}")
        if "minProperties" in schema and len(value) < schema["minProperties"]:
            errors.append(f"{loc}: fewer than {schema['minProperties']} properties")
        if "maxProperties" in schema and len(value) > schema["maxProperties"]:
            errors.append(f"{loc}: more than {schema['maxProperties']} properties")
        props = schema.get("properties", {})
        if schema.get("additionalProperties") is False:
            extra = set(value) - set(props)
            if extra:
                errors.append(f"{loc}: unexpected keys {sorted(extra)}")
        for key, prop_schema in props.items():
            if key in value:
                errors.extend(_validate_schema(value[key], prop_schema, f"{loc}.{key}"))
    return errors


def test_json_schemas_validate_live_artifacts_and_reject_mutations(tmp_path: Path) -> None:
    schema_dir = paths.ROOT / "spec/conformance/schema"
    schemas = {
        path.name: json.loads(path.read_text(encoding="utf-8"))
        for path in sorted(schema_dir.glob("*.schema.json"))
    }
    assert set(schemas) == {
        "case-list.schema.json",
        "observations.schema.json",
        "rules.schema.json",
    }
    for schema in schemas.values():
        _assert_schema_supported(schema)

    rules_data = tomllib.loads(paths.RULES_FILE.read_text(encoding="utf-8"))
    assert _validate_schema(rules_data, schemas["rules.schema.json"]) == []
    bad_rules = {"rule": [{**rules_data["rule"][0], "id": "BAD"}]}
    assert _validate_schema(bad_rules, schemas["rules.schema.json"])

    catalog = case_catalog()
    assert _validate_schema(catalog, schemas["case-list.schema.json"]) == []
    bad_catalog = {**catalog, "grammar_sha256": "not-a-sha"}
    assert _validate_schema(bad_catalog, schemas["case-list.schema.json"])

    sample = Observation(
        case_id="inc-int",
        layer="dynamic",
        status="ok",
        observed={"value": "1"},
        source_sha256="a" * 64,
        grammar_sha256="b" * 64,
        checker_name="reference",
        checker_revision="0.1.0",
        binding="answer",
    )
    record_observation(sample, tmp_path)
    recorded = json.loads((tmp_path / "dynamic/inc-int/reference.json").read_text(encoding="utf-8"))
    assert _validate_schema(recorded, schemas["observations.schema.json"]) == []
    bad_obs = {"observations": [{**recorded["observations"][0], "result": {"status": "bogus"}}]}
    assert _validate_schema(bad_obs, schemas["observations.schema.json"])


def test_header_diagnostic_rule_consistency(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    bad_universe = tmp_path / "bad_universe.sp"
    bad_universe.write_text("type C; type A: C;\n", encoding="utf-8")
    ok_file = tmp_path / "ok.sp"
    ok_file.write_text("static x: Int = 1;\n", encoding="utf-8")

    wrong_rule, right_rule, clean = list(
        iter_header_items(
            [
                HeaderCheck(bad_universe, "consistent", ("S-structure-not-data-eq",)),
                HeaderCheck(bad_universe, "rejected", ("S-type-item-membership",)),
                HeaderCheck(ok_file, "consistent", ("S-structure-not-data-eq",)),
            ]
        )
    )
    assert wrong_rule.status == "fail"
    assert "E_TYPE_UNIVERSE does not match declared rules" in wrong_rule.detail
    assert right_rule.status == "pass"
    assert clean.status == "pass"

    from spore_spec import syntax as syntax_mod
    from spore_spec.ohm import OhmResult

    monkeypatch.setattr(
        syntax_mod,
        "parse_batch",
        lambda _items: [
            OhmResult(
                True,
                {
                    "status": "rejected",
                    "diagnostics": [{"code": "E_NEW", "start": 0, "end": 1, "message": "m"}],
                },
                0,
                "",
                (),
            )
        ],
    )
    unmapped = next(iter_header_items([HeaderCheck(ok_file, "consistent", ("S-where",))]))
    assert unmapped.status == "fail"
    assert "unmapped header diagnostic E_NEW" in unmapped.detail

    monkeypatch.setattr(
        syntax_mod,
        "parse_batch",
        lambda _items: [OhmResult(True, {"status": "weird", "diagnostics": []}, 0, "", ())],
    )
    with pytest.raises(OhmError, match="unexpected header status"):
        list(iter_header_items([HeaderCheck(ok_file, "ok")]))


def test_accept_cst_golden_roundtrip(tmp_path: Path) -> None:
    source = tmp_path / "tiny.sp"
    source.write_text("static value = 1;\n", encoding="utf-8")
    spec = CaseSpec(id="tiny", stop="syntax/accept", sources=(source,))
    missing = check_spec_grammar(spec)
    assert missing.status == "fail"
    assert "missing CST golden" in missing.detail
    wrote = check_spec_grammar(spec, write=True)
    assert wrote.status == "pass"
    assert (tmp_path / "tiny.cst.json").is_file()
    matched = check_spec_grammar(spec)
    assert matched.status == "pass"
    assert matched.word == "cst"
    (tmp_path / "tiny.cst.json").write_text('{"n": "not-the-tree"}\n', encoding="utf-8")
    mismatch = check_spec_grammar(spec)
    assert mismatch.status == "fail"


def test_orphan_cst_golden_is_rejected(tmp_path: Path) -> None:
    accept = tmp_path / "syntax" / "accept"
    accept.mkdir(parents=True)
    (accept / "gone.cst.json").write_text("{}\n", encoding="utf-8")
    _, problems = inspect_cases(tmp_path)
    assert any("orphan CST golden" in detail for _, detail in problems)


def test_external_examples_are_checked_with_the_spec_grammar(tmp_path: Path) -> None:
    (tmp_path / "valid.sp").write_text("static value = 1;\n", encoding="utf-8")
    (tmp_path / "invalid.sp").write_text("static value = ;\n", encoding="utf-8")
    items = {item.name: item for item in iter_example_items(example_files(tmp_path))}
    assert items["valid.sp"].status == "pass"
    assert items["invalid.sp"].status == "fail"
    assert items["invalid.sp"].detail


def test_unknown_rule_id_is_rejected(tmp_path: Path) -> None:
    static = tmp_path / "static" / "reject"
    static.mkdir(parents=True)
    (static / "broken.toml").write_text('rules = ["S-nope"]\n', encoding="utf-8")
    (static / "broken.sp").write_text("static value: Int = 1;\n", encoding="utf-8")
    _, problems = inspect_cases(tmp_path)
    assert problems
    assert "S-nope" in problems[0][1]
    try:
        load_cases(tmp_path)
    except CaseLoadError as error:
        assert "S-nope" in str(error)
    else:
        raise AssertionError("expected CaseLoadError")


def test_checked_rules_have_explicit_case_coverage() -> None:
    rules = load_rules()
    cited = {rule for case in load_cases() for rule in case.rules}
    assert {r.id for r in rules.values() if r.status == "checked"} <= cited


@pytest.mark.parametrize(
    ("rule_id", "layer", "status"),
    [
        ("S-scope", "syntax", "checked"),
        ("G-", "syntax", "checked"),
        ("D-value", "runtime", "checked"),
        ("C-choice", "contract", "verified"),
    ],
)
def test_invalid_rule_metadata_is_rejected(
    tmp_path: Path, rule_id: str, layer: str, status: str
) -> None:
    path = tmp_path / "rules.toml"
    path.write_text(
        f'[[rule]]\nid = "{rule_id}"\nlayer = "{layer}"\nstatus = "{status}"\n',
        encoding="utf-8",
    )
    with pytest.raises(CaseLoadError):
        load_rules(path)


VALID_RULE = (
    '[[rule]]\nid = "S-match"\nlayer = "static"\nstatus = "checked"\n'
    'summary = "Matches are exhaustive."\ndoc = "spec/semantics.md#s-match"\n'
)


def test_rule_summary_and_doc_anchor_are_loaded(tmp_path: Path) -> None:
    path = tmp_path / "rules.toml"
    path.write_text(VALID_RULE, encoding="utf-8")
    rule = load_rules(path)["S-match"]
    assert rule.summary == "Matches are exhaustive."
    assert rule.doc == "spec/semantics.md#s-match"


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ('doc = "spec/semantics.md#s-match"', 'doc = "spec/semantics.md#s-missing"'),
        ('doc = "spec/semantics.md#s-match"', 'doc = "spec/absent.md#s-match"'),
        ('doc = "spec/semantics.md#s-match"', 'doc = "spec/semantics.md"'),
        ('summary = "Matches are exhaustive."', 'summary = ""'),
        ('summary = "Matches are exhaustive."', 'summary = "one\\ntwo"'),
        ('summary = "Matches are exhaustive."', f'summary = "{"x" * 161}"'),
    ],
)
def test_rule_summary_and_doc_are_validated(tmp_path: Path, old: str, new: str) -> None:
    path = tmp_path / "rules.toml"
    path.write_text(VALID_RULE.replace(old, new), encoding="utf-8")
    with pytest.raises(CaseLoadError):
        load_rules(path)


def test_structure_expectation_cannot_coerce_a_string_to_true(tmp_path: Path) -> None:
    directory = tmp_path / "syntax/structure"
    directory.mkdir(parents=True)
    (directory / "bad.toml").write_text(
        'sources = ["a.sp", "b.sp"]\nsame = "false"\nrules = ["G-axiom"]\n', encoding="utf-8"
    )
    cases, problems = inspect_cases(tmp_path)
    assert not cases
    assert any("same must be a boolean" in message for _, message in problems)


def test_binding_rejects_unknown_fields(tmp_path: Path) -> None:
    folder = tmp_path / "static/accept"
    folder.mkdir(parents=True)
    (folder / "f.sp").write_text("fn f() -> Int { 1 }", encoding="utf-8")
    (folder / "f.toml").write_text(
        '[[binding]]\nname = "f"\ntype = "() -> Int"\nunused_effects = []\n', encoding="utf-8"
    )
    _, problems = inspect_cases(tmp_path)
    assert any("unknown binding fields" in detail for _, detail in problems)


def test_integer_division_requires_static_rejection_before_evaluation() -> None:
    rules = load_rules()
    assert "C-div-zero" not in rules
    cases = {case.id: case for case in load_cases()}
    for name in (
        "div-zero",
        "erased-input-division",
        "erasure-div-zero",
        "divisor-unproven",
        "divisor-type-level",
        "remainder-zero",
    ):
        case = cases[name]
        assert case.requirement == "must"
        assert "S-integer-division" in case.rules
        assert claims_for(case) == [
            {"layer": "syntax", "kind": "accept", "expect": "accept"},
            {"layer": "static", "kind": "accept", "expect": "reject"},
        ]


def test_retired_failure_directory_cannot_be_silently_skipped(tmp_path: Path) -> None:
    directory = tmp_path / "dynamic/fail"
    directory.mkdir(parents=True)
    (directory / "bad.sp").write_text("static n = 1 / 0;", encoding="utf-8")
    with pytest.raises(CaseLoadError, match="not a case directory"):
        load_cases(tmp_path)


@pytest.mark.parametrize(
    ("field", "message"),
    [
        ('failure = "division by zero"', "unknown fields failure"),
        ('choice = "C-div-zero"', "registered contract rule"),
        ('choice = "S-app"', "registered contract rule"),
        ('requirement = "should"', "unknown requirement"),
        ('requirement = "may"', "allowed outcomes"),
        ('requirement = "implementation-defined"', "needs choice"),
        ('[[binding]]\nname = "n"\ntype = "Int"', "static reject cannot declare bindings"),
        ('[context]\nstandard_module = "builtin"\nuser_module = "builtin"', "exactly one"),
        ('[context]\nother = "builtin"', "unknown context fields"),
    ],
)
def test_rejects_invalid_outcomes(tmp_path: Path, field: str, message: str) -> None:
    directory = tmp_path / "static/reject"
    directory.mkdir(parents=True)
    (directory / "bad.sp").write_text("static n = 1 / 0;", encoding="utf-8")
    (directory / "bad.toml").write_text(f'rules = ["S-app"]\n{field}\n', encoding="utf-8")
    with pytest.raises(CaseLoadError, match=message):
        load_cases(tmp_path)


def test_rejects_duplicate_rules_and_non_list_structure_sources(tmp_path: Path) -> None:
    static = tmp_path / "static/reject"
    static.mkdir(parents=True)
    (static / "dup.sp").write_text("static n = 1;", encoding="utf-8")
    (static / "dup.toml").write_text('rules = ["S-app", "S-app"]\n', encoding="utf-8")
    with pytest.raises(CaseLoadError, match="duplicate rules S-app"):
        load_cases(tmp_path)

    structure = tmp_path / "syntax/structure"
    structure.mkdir(parents=True)
    (structure / "bad.toml").write_text('sources = "ab"\nsame = true\n', encoding="utf-8")
    _, problems = inspect_cases(tmp_path)
    assert any("structure sources must be a pair" in detail for _, detail in problems)


def test_binding_check_catches_missing_top_level_binding(tmp_path: Path) -> None:
    source = tmp_path / "sample.sp"
    source.write_text("static present: Int = 1;\n", encoding="utf-8")
    broken = tmp_path / "broken.sp"
    broken.write_text("static = ;\n", encoding="utf-8")
    ok_spec = CaseSpec("ok", "dynamic/ok", (source,), bindings=(Binding("present", "Int", "1"),))
    bad_spec = CaseSpec("bad", "dynamic/ok", (source,), bindings=(Binding("absent", "Int", "1"),))
    syntax_spec = CaseSpec("syn", "dynamic/ok", (broken,), bindings=(Binding("x", "Int", "1"),))
    items = list(iter_binding_items([ok_spec, bad_spec, syntax_spec]))
    assert items[0].status == "pass"
    assert items[1].status == "fail"
    assert "absent" in items[1].detail
    assert items[2].status == "fail"
    assert items[2].word == "syntax error"

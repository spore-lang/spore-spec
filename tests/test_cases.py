from __future__ import annotations

from pathlib import Path

import pytest

from spore_spec.catalog import claims_for, inspect_cases, load_cases, load_rules
from spore_spec.models import Binding, CaseLoadError, CaseSpec
from spore_spec.paths import example_files
from spore_spec.syntax import (
    check_spec_grammar,
    iter_binding_items,
    iter_case_items,
    iter_example_items,
    iter_shape_items,
)


def test_cases_are_well_formed() -> None:
    specs, problems = inspect_cases()
    assert problems == [], problems
    assert specs


def test_grammar_accepts_and_rejects_as_cases_require() -> None:
    _, specs = iter_shape_items()
    for spec, item in zip(specs, iter_case_items(specs), strict=True):
        assert item.status == "pass", f"{item.name}: {item.detail}"
        if spec.stop == "syntax/structure":
            assert item.word == ("same" if spec.same else "diff"), item.name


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
    ok_spec = CaseSpec("ok", "dynamic/ok", (source,), bindings=(Binding("present", "Int", "1"),))
    bad_spec = CaseSpec("bad", "dynamic/ok", (source,), bindings=(Binding("absent", "Int", "1"),))
    items = list(iter_binding_items([ok_spec, bad_spec]))
    assert items[0].status == "pass"
    assert items[1].status == "fail"
    assert "absent" in items[1].detail

from __future__ import annotations

import json
from dataclasses import replace
from pathlib import Path

import pytest

from spore_spec.catalog import digest_files, grammar_digest
from spore_spec.conformance.evidence import (
    check_evidence_files,
    load_implementation,
    record_observation,
)
from spore_spec.conformance.verdict import judge
from spore_spec.models import (
    Binding,
    CaseLoadError,
    CaseSpec,
    Implementation,
    Layer,
    Observation,
    ObservationStatus,
)


def _impl() -> Implementation:
    return Implementation(
        name="reference",
        version="0.1.0",
        choices={"C-uncovered": "unknown"},
    )


def _obs(
    *,
    case_id: str = "demo",
    layer: Layer = "dynamic",
    status: ObservationStatus = "ok",
    observed: dict[str, object] | None = None,
    source_sha256: str = "aa",
    grammar_sha256: str = "bb",
    checker_revision: str = "0.1.0",
) -> Observation:
    return Observation(
        case_id=case_id,
        layer=layer,
        status=status,
        observed={} if observed is None else observed,
        source_sha256=source_sha256,
        grammar_sha256=grammar_sha256,
        checker_name="reference",
        checker_revision=checker_revision,
    )


@pytest.mark.parametrize(
    ("spec", "layer", "observed"),
    [
        (CaseSpec("demo", "syntax/structure", (), same=True), "syntax", {"same": True}),
        (
            CaseSpec("demo", "static/accept", (), bindings=(Binding("answer", type_name="Int"),)),
            "static",
            {"type": "Int"},
        ),
        (
            CaseSpec("demo", "dynamic/ok", (), bindings=(Binding("answer", value="42"),)),
            "dynamic",
            {"value": "42"},
        ),
        (
            CaseSpec("demo", "static/reject", (), requirement="may", allowed=("unknown",)),
            "contract",
            {"choice": "unknown"},
        ),
    ],
    ids=["structure", "static", "dynamic", "contract"],
)
@pytest.mark.parametrize(("status", "expected"), [("unknown", "uncovered"), ("crashed", "fail")])
def test_non_results_cannot_satisfy_matching_claims(
    spec, layer, observed, status, expected
) -> None:
    observation = _obs(layer=layer, status=status, observed=observed)
    verdict = judge(spec, observation, _impl())
    assert verdict.status == expected
    assert verdict.observation is observation


@pytest.mark.parametrize(
    ("observed", "expected"),
    [
        ({"value": "42"}, "pass"),
        ({"value": "42", "matched": False}, "pass"),
        ({"failure": "division by zero"}, "fail"),
        ({"value": "42", "failure": "division by zero"}, "fail"),
        ({"value": "41"}, "fail"),
        ({"value": "41", "matched": True}, "fail"),
        ({}, "fail"),
        ({"value": None}, "fail"),
        ({"value": 42}, "fail"),
        ({"value": {"int": 42}}, "fail"),
    ],
)
def test_must_value_is_compared_by_the_suite(observed, expected) -> None:
    spec = CaseSpec(
        id="demo",
        stop="dynamic/ok",
        sources=(),
        bindings=(Binding("answer", value="42"),),
    )
    observation = _obs(observed=observed)
    verdict = judge(spec, observation, _impl())
    assert verdict.status == expected


def test_rejected_evaluation_cannot_supply_a_value() -> None:
    spec = CaseSpec("demo", "dynamic/ok", (), bindings=(Binding("answer", value="42"),))
    result = _obs(status="rejected", observed={"value": "42"})
    assert judge(spec, result, _impl()).status == "fail"


def test_may_allows_listed_outcomes() -> None:
    spec = CaseSpec(
        id="demo",
        stop="static/reject",
        sources=(),
        requirement="may",
        allowed=("unknown", "checked"),
        choice="C-uncovered",
    )
    ok = _obs(layer="contract", observed={"choice": "unknown"})
    bad = _obs(layer="contract", observed={"choice": "ok"})
    assert judge(spec, ok, _impl()).status == "pass"
    assert judge(spec, bad, _impl()).status == "fail"


def test_implementation_defined_matches_catalog() -> None:
    spec = CaseSpec(
        id="demo",
        stop="static/reject",
        sources=(),
        requirement="implementation-defined",
        choice="C-uncovered",
    )
    ok = _obs(layer="contract", observed={"choice": "unknown"})
    bad = _obs(layer="contract", observed={"choice": "checked"})
    assert judge(spec, ok, _impl()).status == "pass"
    assert judge(spec, bad, _impl()).status == "fail"


def test_evidence_dedup_and_stale(tmp_path: Path) -> None:
    first = _obs(case_id="inc", layer="static", observed={"type": "Int"})
    assert record_observation(first, tmp_path) == "new"
    confirmed = replace(first, checker_revision="0.1.1")
    assert record_observation(confirmed, tmp_path) == "exists"
    assert record_observation(confirmed, tmp_path) == "exists"
    stale = _obs(
        case_id="inc",
        layer="static",
        observed={"type": "Int"},
        source_sha256="cc",
        checker_revision="0.1.2",
    )
    assert record_observation(stale, tmp_path) == "new"
    path = tmp_path / "static" / "inc" / "reference.json"
    records = json.loads(path.read_text(encoding="utf-8"))["observations"]
    assert [(item["subject"]["source_sha256"], item["stale"]) for item in records] == [
        ("aa", True),
        ("cc", False),
    ]
    assert records[0]["confirmed_revisions"] == ["0.1.0", "0.1.1"]
    assert records[1]["confirmed_revisions"] == ["0.1.2"]


def test_evidence_check_rejects_contradiction(tmp_path: Path) -> None:
    spec = CaseSpec(
        id="inc",
        stop="static/accept",
        sources=(),
        bindings=(Binding("answer", type_name="Int"),),
    )
    observation = _obs(
        case_id="inc",
        layer="static",
        observed={"type": "Bool"},
        source_sha256=digest_files(()),
        grammar_sha256=grammar_digest(),
    )
    record_observation(observation, tmp_path)
    path = tmp_path / "static" / "inc" / "reference.json"
    impls = tmp_path / "impls"
    impls.mkdir()
    (impls / "reference.toml").write_text(
        'name = "reference"\nversion = "0.1.0"\n',
        encoding="utf-8",
    )
    verdicts = check_evidence_files([path], cases=[spec], implementations_root=impls)
    assert any(item.status == "fail" for item in verdicts)
    assert "inc" in verdicts[0].case_id


@pytest.mark.parametrize("expected", [(), ("Console", "Diverge")])
def test_unused_effects_are_checked_per_definition(expected: tuple[str, ...]) -> None:
    binding = Binding("f", "() -[Console, Diverge]-> Int", unused_effects=expected)
    spec = CaseSpec("demo", "static/accept", (), bindings=(binding,))
    observed: dict[str, object] = {"binding": "f", "type": binding.type_name}
    valid = _obs(layer="static", observed={**observed, "unused_effects": list(expected)})
    assert judge(spec, valid, _impl()).status == "pass"
    invalid_results: list[dict[str, object]] = [
        observed,
        {**observed, "unused_effects": ["Console"]},
        {"binding": "other"},
    ]
    for invalid in invalid_results:
        assert judge(spec, _obs(layer="static", observed=invalid), _impl()).status == "fail"
    assert judge(spec, replace(valid, status="unknown"), _impl()).status == "uncovered"


def test_implementation_cannot_select_runtime_division_failure(tmp_path: Path) -> None:
    (tmp_path / "old.toml").write_text(
        'name = "old"\nversion = "1"\n[choices]\nC-div-zero = "runtime-failure"\n',
        encoding="utf-8",
    )
    with pytest.raises(CaseLoadError, match="unknown implementation choice"):
        load_implementation("old", tmp_path)

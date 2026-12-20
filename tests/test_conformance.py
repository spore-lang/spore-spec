from __future__ import annotations

import json
from dataclasses import replace
from pathlib import Path
from typing import cast

import pytest

from spore_spec.catalog import digest_files, grammar_digest
from spore_spec.conformance.evidence import (
    check_evidence_files,
    collect_evidence_paths,
    evidence_path,
    list_evidence_files,
    load_implementation,
    record_observation,
    record_passing,
)
from spore_spec.conformance.verdict import failed, judge
from spore_spec.models import (
    Binding,
    CaseLoadError,
    CaseSpec,
    Implementation,
    Layer,
    Observation,
    ObservationStatus,
    Verdict,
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
    binding: str | None = None,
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
        binding=binding,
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


def test_implementation_cannot_select_runtime_division_failure(tmp_path: Path) -> None:
    (tmp_path / "old.toml").write_text(
        'name = "old"\nversion = "1"\n[choices]\nC-div-zero = "runtime-failure"\n',
        encoding="utf-8",
    )
    with pytest.raises(CaseLoadError, match="unknown implementation choice"):
        load_implementation("old", tmp_path)


def test_judge_rejects_cross_layer_inconsistent_and_bogus_observations() -> None:
    impl = _impl()
    syntax_reject = CaseSpec("bad", "syntax/reject", ())
    syntax_accept = CaseSpec("ok", "syntax/accept", ())
    structure = CaseSpec("eq", "syntax/structure", (), same=True)
    multi = CaseSpec(
        "multi",
        "static/accept",
        (),
        bindings=(Binding("a", type_name="Int"), Binding("b", type_name="Str")),
    )
    assert judge(syntax_reject, _obs(layer="static", status="ok"), impl).status == "fail"
    assert (
        judge(
            syntax_accept, _obs(layer="syntax", status="ok", observed={"accepted": False}), impl
        ).status
        == "fail"
    )
    assert (
        judge(structure, _obs(layer="dynamic", status="ok", observed={"same": True}), impl).status
        == "fail"
    )
    assert judge(syntax_accept, _obs(layer="contract", status="ok"), impl).status == "fail"
    assert (
        judge(
            multi,
            _obs(layer="static", status="ok", observed={"binding": "missing", "type": "Bool"}),
            impl,
        ).status
        == "fail"
    )
    assert judge(multi, _obs(layer="static", status="ok", observed={}), impl).status == "fail"
    bogus = cast(ObservationStatus, "bogus")
    assert judge(syntax_reject, _obs(layer="syntax", status=bogus), impl).status == "fail"
    assert (
        judge(
            CaseSpec("plain", "static/accept", ()), _obs(layer="static", status=bogus), impl
        ).status
        == "fail"
    )


def test_record_observation_keeps_sibling_bindings_fresh_and_preserves_claim_binding(
    tmp_path: Path,
) -> None:
    first = _obs(case_id="pair", layer="dynamic", observed={"value": "1"}, binding="yes")
    second = _obs(case_id="pair", layer="dynamic", observed={"value": "0"}, binding="no")
    assert record_observation(first, tmp_path) == "new"
    assert record_observation(second, tmp_path) == "new"
    path = tmp_path / "dynamic" / "pair" / "reference.json"
    records = json.loads(path.read_text(encoding="utf-8"))["observations"]
    assert [
        (item["claim"]["binding"], item["claim"]["kind"], item["stale"]) for item in records
    ] == [
        ("yes", "value", False),
        ("no", "value", False),
    ]
    assert all("binding" not in item["result"]["observed"] for item in records)
    updated_first = replace(first, source_sha256="cc", checker_revision="0.1.1")
    assert record_observation(updated_first, tmp_path) == "new"
    records = json.loads(path.read_text(encoding="utf-8"))["observations"]
    assert [
        (item["claim"]["binding"], item["subject"]["source_sha256"], item["stale"])
        for item in records
    ] == [
        ("yes", "aa", True),
        ("no", "aa", False),
        ("yes", "cc", False),
    ]


def test_evidence_rejects_invalid_status_layer_and_path_traversal(tmp_path: Path) -> None:
    with pytest.raises(CaseLoadError, match="invalid implementation name"):
        load_implementation("../escape", tmp_path)
    bad = tmp_path / "bad.json"
    bad.write_text(
        json.dumps(
            {
                "observations": [
                    {
                        "subject": {
                            "case": "../evil",
                            "source_sha256": "aa",
                            "grammar_sha256": "bb",
                        },
                        "claim": {"layer": "syntax", "kind": "accept", "binding": None},
                        "result": {"status": "ok", "observed": {"accepted": True}},
                        "checker": {"name": "reference", "revision": "1"},
                    },
                    {
                        "subject": {"case": "demo", "source_sha256": "aa", "grammar_sha256": "bb"},
                        "claim": {"layer": "syntax", "kind": "accept", "binding": None},
                        "result": {"status": "bogus", "observed": {}},
                        "checker": {"name": "reference", "revision": "1"},
                    },
                ]
            }
        ),
        encoding="utf-8",
    )
    verdicts = check_evidence_files([bad], cases=[], implementations_root=tmp_path)
    assert [v.status for v in verdicts] == ["fail", "fail"]
    assert "invalid case id" in verdicts[0].detail
    assert "unknown result status" in verdicts[1].detail


def test_judge_covers_syntax_static_dynamic_and_contract_edge_branches() -> None:
    impl = _impl()
    plain_impl = Implementation(name="bare", version="0.1.0", choices={})
    syntax_reject = CaseSpec("s-rej", "syntax/reject", ())
    syntax_accept = CaseSpec("s-acc", "syntax/accept", ())
    static_reject = CaseSpec("st-rej", "static/reject", ())
    static_accept = CaseSpec("st-acc", "static/accept", ())
    dyn_no_val = CaseSpec("dyn", "dynamic/ok", (), bindings=(Binding("x", type_name="Int"),))

    assert judge(syntax_accept, _obs(layer=cast(Layer, "bogus")), impl).status == "fail"
    assert judge(syntax_reject, _obs(layer="syntax", status="ok"), impl).status == "fail"
    assert judge(syntax_accept, _obs(layer="syntax", status="rejected"), impl).status == "fail"

    assert judge(static_reject, _obs(layer="static", status="rejected"), impl).status == "pass"
    assert judge(static_reject, _obs(layer="static", status="ok"), impl).status == "fail"
    assert (
        judge(
            static_reject,
            _obs(layer="static", status="rejected", observed={"accepted": True}),
            impl,
        ).status
        == "fail"
    )
    assert judge(static_accept, _obs(layer="static", status="rejected"), impl).status == "fail"
    assert (
        judge(
            static_accept, _obs(layer="static", status="ok", observed={"accepted": False}), impl
        ).status
        == "fail"
    )
    assert (
        judge(static_accept, _obs(layer="static", status="ok", binding="extra"), impl).status
        == "fail"
    )
    assert judge(static_accept, _obs(layer="static", status="ok"), impl).status == "pass"

    assert (
        judge(dyn_no_val, _obs(layer="dynamic", status="ok", observed={"value": "1"}), impl).status
        == "fail"
    )
    assert (
        judge(
            CaseSpec("no-choice", "static/reject", (), requirement="implementation-defined"),
            _obs(layer="contract", observed={"choice": "unknown"}),
            impl,
        ).status
        == "fail"
    )
    assert (
        judge(
            CaseSpec(
                "missing-choice",
                "static/reject",
                (),
                requirement="implementation-defined",
                choice="C-uncovered",
            ),
            _obs(layer="contract", observed={"choice": "unknown"}),
            plain_impl,
        ).status
        == "fail"
    )
    assert not failed([Verdict("a", "syntax", "pass")])
    assert failed([Verdict("a", "syntax", "fail")])


def test_evidence_loading_recording_and_validation_edges(tmp_path: Path) -> None:
    impls = tmp_path / "impls"
    impls.mkdir()
    with pytest.raises(CaseLoadError, match="missing implementation catalog"):
        load_implementation("absent", impls)
    (impls / "good.toml").write_text(
        'name = "good"\nversion = "1"\n[choices]\nC-uncovered = "unknown"\n',
        encoding="utf-8",
    )
    assert load_implementation("good", impls).choices == {"C-uncovered": "unknown"}

    with pytest.raises(ValueError, match="invalid layer"):
        evidence_path(_obs(layer=cast(Layer, "bogus")), tmp_path)

    obs = _obs(case_id="demo", layer="static", observed={"type": "Int"})
    passing = Verdict("demo", "static", "pass", "", obs)
    failing = Verdict("demo", "static", "fail", "bad", obs)
    no_obs = Verdict("demo", "static", "pass")
    ev_root = tmp_path / "ev"
    assert list_evidence_files(ev_root) == []
    assert record_passing([passing, failing, no_obs], ev_root) == (1, 0)
    assert record_passing([passing], ev_root) == (0, 1)
    assert len(list_evidence_files(ev_root)) == 1
    assert collect_evidence_paths([ev_root]) == list_evidence_files(ev_root)

    empty_file = tmp_path / "static" / "demo" / "empty.json"
    empty_file.parent.mkdir(parents=True)
    empty_file.write_text('{"observations": []}\n', encoding="utf-8")
    empty_verdicts = check_evidence_files([empty_file], cases=[], implementations_root=impls)
    assert len(empty_verdicts) == 1
    assert (empty_verdicts[0].layer, empty_verdicts[0].status) == ("static", "fail")

    spec = CaseSpec("known", "static/accept", ())
    mixed = tmp_path / "mixed.json"
    mixed.write_text(
        json.dumps(
            {
                "observations": [
                    {
                        "subject": {
                            "case": "unknown-id",
                            "source_sha256": "aa",
                            "grammar_sha256": "bb",
                        },
                        "claim": {"layer": "static", "kind": "accept", "binding": None},
                        "result": {"status": "ok", "observed": {}},
                        "checker": {"name": "good", "revision": "1"},
                    },
                    {
                        "subject": {
                            "case": "known",
                            "source_sha256": "stale",
                            "grammar_sha256": "bb",
                        },
                        "claim": {"layer": "static", "kind": "accept", "binding": None},
                        "result": {"status": "ok", "observed": {}},
                        "checker": {"name": "good", "revision": "1"},
                    },
                    {
                        "subject": {"case": "known", "source_sha256": "aa", "grammar_sha256": "bb"},
                        "claim": {"layer": "bogus", "kind": "accept"},
                        "result": {"status": "ok", "observed": {}},
                        "checker": {"name": "good", "revision": "1"},
                    },
                    {
                        "subject": {"case": "known", "source_sha256": "aa", "grammar_sha256": "bb"},
                        "claim": {"layer": "static", "kind": "bogus"},
                        "result": {"status": "ok", "observed": {}},
                        "checker": {"name": "good", "revision": "1"},
                    },
                    {
                        "subject": {"case": "known", "source_sha256": "aa", "grammar_sha256": "bb"},
                        "claim": {"layer": "static", "kind": "accept"},
                        "result": {"status": "ok", "observed": ["not-dict"]},
                        "checker": {"name": "good", "revision": "1"},
                    },
                    {
                        "subject": {"case": "known", "source_sha256": "aa", "grammar_sha256": "bb"},
                        "claim": {"layer": "static", "kind": "accept", "binding": 123},
                        "result": {"status": "ok", "observed": {}},
                        "checker": {"name": "good", "revision": "1"},
                    },
                ]
            }
        ),
        encoding="utf-8",
    )
    verdicts = check_evidence_files([mixed], cases=[spec], implementations_root=impls)
    assert [v.status for v in verdicts] == ["fail", "uncovered", "fail", "fail", "fail", "fail"]
    assert "unknown case" in verdicts[0].detail
    assert "stale hashes" in verdicts[1].detail
    assert "unknown claim layer" in verdicts[2].detail
    assert "unknown claim kind" in verdicts[3].detail
    assert "observed must be an object" in verdicts[4].detail
    assert "claim binding must be a string" in verdicts[5].detail

"""The black-box boundary must keep expectations out of the compiler."""

from dataclasses import replace
from pathlib import Path

import pytest

from rust_observer import observe, request
from spore_spec.catalog import catalog_entry, digest_files, load_cases
from spore_spec.conformance.verdict import judge
from spore_spec.models import Binding, CaseSpec, Implementation

IMPL = Implementation("test", "1")


def sample(tmp_path: Path) -> CaseSpec:
    source = tmp_path / "expr.sp"
    source.write_bytes(b"static x = 2;\r\n")
    return CaseSpec("expr", "dynamic/ok", (source,), bindings=(Binding("x", "Int", "2"),))


def test_expectations_cannot_influence_the_request(tmp_path: Path):
    case = sample(tmp_path)
    wrong = replace(case, id="other", bindings=(Binding("x", "Bool", "false"),))
    assert (
        request(case)
        == request(wrong)
        == {"source": "static x = 2;\r\n", "bindings": ["x"], "stage": "dynamic"}
    )
    reply = {
        "parse": True,
        "ok": True,
        "types": {"x": "Int"},
        "values": {"x": "2"},
    }
    results = observe(case, "grammar", IMPL, "build", reply)
    assert len(results) == 3
    for observation, record in results:
        assert judge(case, observation, IMPL).status == "pass"
        assert record["subject"]["source_sha256"] == digest_files(case.sources)
        assert "expect" not in record["claim"]
    assert [
        judge(wrong, obs, IMPL).status for obs, _ in observe(wrong, "grammar", IMPL, "build", reply)
    ] == ["pass", "fail", "fail"]


@pytest.mark.parametrize(
    ("reply", "verdicts"),
    [
        ({"crash": "timeout"}, ["fail", "fail", "fail"]),
        ({"parse": False}, ["fail", "uncovered", "uncovered"]),
        ({"parse": True, "ok": False}, ["pass", "fail", "uncovered"]),
        ({"parse": True, "ok": True}, ["pass", "uncovered", "uncovered"]),
        (
            {
                "parse": True,
                "ok": True,
                "values": {"x": "2"},
            },
            ["pass", "uncovered", "pass"],
        ),
        (
            {
                "parse": True,
                "ok": True,
                "types": {"x": "Int"},
                "values": {"x": "2"},
                "errors": {"x": "abort"},
            },
            ["pass", "pass", "fail"],
        ),
    ],
)
def test_partial_observations_cannot_fill_missing_claims(tmp_path: Path, reply, verdicts):
    case = sample(tmp_path)
    rows = observe(case, "grammar", IMPL, "build", reply)
    assert [judge(case, obs, IMPL).status for obs, _ in rows] == verdicts


def test_protocol_selects_the_package_independently_of_the_program(tmp_path: Path):
    case = replace(sample(tmp_path), stop="static/reject", bindings=())
    user = replace(case, id="primitive-user-builtin", context=(("user_module", "builtin"),))
    builtin = replace(
        case,
        id="primitive-annotation-must-be-type",
        context=(("standard_module", "builtin"),),
    )
    assert request(user)["user_module"] == request(builtin)["standard_module"] == "builtin"
    assert "standard_module" not in request(user)
    assert request(user)["source"] == request(builtin)["source"]
    assert catalog_entry(user)["context"] == {"user_module": "builtin"}
    assert catalog_entry(builtin)["context"] == {"standard_module": "builtin"}
    loaded = {item.id: dict(item.context) for item in load_cases() if item.context}
    assert loaded == {
        "primitive-outside-builtin": {"standard_module": "os"},
        "primitive-annotation-must-be-type": {"standard_module": "builtin"},
        "primitive-static-id": {"standard_module": "builtin"},
        "primitive-user-builtin": {"user_module": "builtin"},
        "primitive-user-builtin-path": {"user_module": "builtin"},
    }
    rejected = observe(user, "grammar", IMPL, "build", {"parse": False})[-1][0]
    assert judge(user, rejected, IMPL).status == "uncovered"


def test_missing_static_type_stays_uncovered(tmp_path: Path):
    case = replace(sample(tmp_path), stop="static/accept", bindings=(Binding("x", "Int"),))
    data = {"parse": True, "ok": True}
    for types, status in [({}, "uncovered"), ({"x": "Bool"}, "fail"), ({"x": "Int"}, "pass")]:
        observation = observe(case, "grammar", IMPL, "build", {**data, "types": types})[-1][0]
        assert judge(case, observation, IMPL).status == status

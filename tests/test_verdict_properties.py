"""Properties of the conformance protocol, independent of language semantics."""

from hypothesis import given
from hypothesis import strategies as st

from spore_spec.conformance.verdict import judge
from spore_spec.models import CaseSpec, Implementation, Layer, Observation, ObservationStatus


def observation(
    observed: dict[str, object], status: ObservationStatus = "ok", layer: Layer = "syntax"
) -> Observation:
    return Observation("demo", layer, status, observed, "aa", "bb", "test", "1")


@given(wanted=st.booleans(), actual=st.one_of(st.booleans(), st.integers(), st.text(), st.none()))
def test_structure_requires_a_boolean_claim(wanted, actual):
    spec = CaseSpec("demo", "syntax/structure", (), same=wanted)
    result = judge(spec, observation({"same": actual}), Implementation("test", "1"))
    assert (result.status == "pass") == (actual is wanted)
    if result.status == "fail":
        assert isinstance(result.detail, str) and result.detail


@given(wanted=st.booleans(), status=st.sampled_from(["rejected", "unknown", "crashed"]))
def test_structure_cannot_pass_a_non_result(wanted, status):
    spec = CaseSpec("demo", "syntax/structure", (), same=wanted)
    result = judge(spec, observation({"same": wanted}, status), Implementation("test", "1"))
    assert result.status == ("uncovered" if status == "unknown" else "fail")


@given(
    keys=st.lists(
        st.sampled_from(["choice", "failure", "value", "type", "same", "accepted"]),
        min_size=1,
        unique=True,
    ),
    token=st.text(min_size=1),
)
def test_contract_claim_priority_does_not_depend_on_insertion_order(keys, token):
    priority = ["choice", "failure", "value", "type", "same", "accepted"]
    winner = min(keys, key=priority.index)
    claims = {key: token if key == winner else token + "-different" for key in keys}
    spec = CaseSpec("demo", "dynamic/fail", (), requirement="may", allowed=(token,))
    result = judge(spec, observation(claims, layer="contract"), Implementation("test", "1"))
    assert result.status == "pass"
    claims[winner] = token + "-different"
    assert (
        judge(spec, observation(claims, layer="contract"), Implementation("test", "1")).status
        == "fail"
    )


def test_contract_without_claim_uses_status():
    spec = CaseSpec("demo", "dynamic/fail", (), requirement="may", allowed=("ok",))
    assert (
        judge(spec, observation({}, layer="contract"), Implementation("test", "1")).status == "pass"
    )

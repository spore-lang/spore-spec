"""Only data in the rendering of the expected carrier can enter a replay."""

from pathlib import Path

import pytest

import replay_rust
from replay_rust import buffers, events, module, nat, natural_tuple, pair, resources, services


def test_the_negative_constructor_uses_the_predecessor_of_the_magnitude():
    assert pair("(-1, 0)") == "((neg 0) , (pos 0))"
    assert pair("(7, -19)") == "((pos 7) , (neg 18))"


def test_event_boundaries_preserve_order_repetitions_and_zero():
    tail = "List[Int].Empty {}"
    for n in (0, 12, 12, 1):
        tail = f"List[Int].Item {{ value: {n}, rest: {tail} }}"
    assert events(tail) == "(1 ∷ 12 ∷ 12 ∷ 0 ∷ [])"


@pytest.mark.parametrize("value", ["", "(1, 2)\npostulate", "(true, 1)", "(1, 2, 3)"])
def test_incomplete_or_extended_pairs_are_not_proofs(value: str):
    with pytest.raises(ValueError):
        pair(value)


@pytest.mark.parametrize(
    "value",
    ["List[Int].Empty {}\n", "List[Int].Item { value: 1, rest: List[Int].Empty {}", "[]"],
)
def test_a_truncated_or_extended_journal_cannot_be_replayed(value: str):
    with pytest.raises(ValueError):
        events(value)


def test_resource_journal_decodes_events_without_reordering_or_deduplicating():
    tail = "List[Int].Empty {}"
    for n in (0, 4, 4, 3):
        tail = f"List[Int].Item {{ value: {n}, rest: {tail} }}"
    assert resources(tail) == (
        "(Log.acquired 1 ∷ Log.released 1 ∷ Log.released 1 ∷ Log.continued ∷ [])"
    )
    with pytest.raises(ValueError):
        resources(tail + "\npostulate")


def test_an_empty_replay_fails():
    with pytest.raises(ValueError):
        module([])


def test_natural_replay_rejects_non_digits():
    assert nat("0") == "0"
    assert nat("42") == "42"
    for bad in ("", "-1", "12\npostulate", "12 "):
        with pytest.raises(ValueError):
            nat(bad)


def test_instance_buffers_preserve_boundaries_and_only_admit_decimal_strings():
    assert buffers('[["1","3"],["2"]]') == '(("1" ∷ "3" ∷ []) , ("2" ∷ []))'
    assert buffers('[[],["12","12"]]') == '([] , ("12" ∷ "12" ∷ []))'
    for bad in ("[[]]", "[[],[],[]]", '{"x":[],"y":[]}', "[[1],[]]", '[["1 postulate"],[]]'):
        with pytest.raises(ValueError):
            buffers(bad)


def test_stages_keep_integer_fields_separate():
    assert natural_tuple("(125, 1253, 3)", 3) == "125 1253 3"
    for value in ["125, 1253, 3", "(125, 3)", "(125, 1253, 3)\npostulate", "(125, 1253, -1)"]:
        with pytest.raises(ValueError):
            natural_tuple(value, 3)


def test_service_journal_admits_only_named_events_and_octets():
    goal, proof = services('["320", ["open","stale","stale"], [20,0,255]]')
    assert goal == (
        "Service.Verified 320 (Service.opened ∷ Service.stale ∷ Service.stale ∷ []) "
        "(20 ∷ 0 ∷ 255 ∷ [])"
    )
    assert proof == "Service.verify refl refl refl"
    for bad in [
        "[]",
        '["320", ["postulate"], []]',
        '["320", [], [true]]',
        '["320", [], [256]]',
        '["320", [], [-1]]',
        '["320", [], "text"]',
        '["320 \\npostulate", [], []]',
    ]:
        with pytest.raises(ValueError):
            services(bad)


def test_report_only_supplies_an_observed_number_to_the_proof():
    # Even an incorrect result reaches Agda, which owns the comparison.
    assert replay_rust.report("31\n") == (
        "Process.Report.Verified 31",
        "Process.Report.verify refl",
    )
    for invalid in ("", "3 0", "30\n\n", "30\npostulate", "\uff13", "0;"):
        with pytest.raises(ValueError):
            replay_rust.report(invalid)


def test_scalar_sweep_covers_exactly_the_unicode_scalars():
    endpoint = 0
    for batch in replay_rust.scalar_batches():
        if endpoint == 0xD800:
            endpoint = 0xE000
        assert batch.start == endpoint and batch.step == 1
        assert batch and len(batch) <= 4096
        assert batch.stop <= 0xD800 or batch.start >= 0xE000
        endpoint = batch.stop
    assert endpoint == 0x110000


def test_scalar_sweep_checks_codes_and_octets_independently(monkeypatch):
    monkeypatch.setattr(replay_rust, "scalar_batches", lambda: iter([range(65, 66)]))

    def sample(code, byte):
        def render(n):
            return f"List[Int].Item {{ value: {n}, rest: List[Int].Empty {{}} }}"

        monkeypatch.setattr(replay_rust, "text_sample", lambda *_: (render(code), render(byte)))
        return replay_rust.check_all_scalars(Path("observer"))

    assert sample(65, 65) == (1, 1)
    with pytest.raises(ValueError, match="scalar mismatch"):
        sample(66, 65)
    with pytest.raises(ValueError, match="UTF-8 mismatch"):
        sample(65, 66)

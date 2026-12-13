from __future__ import annotations

from collections.abc import Sequence

from spore_spec.models import (
    Binding,
    CaseSpec,
    Implementation,
    Observation,
    Verdict,
    VerdictStatus,
)


def failed(verdicts: Sequence[Verdict]) -> bool:
    return any(item.status == "fail" for item in verdicts)


def judge(spec: CaseSpec, observation: Observation, implementation: Implementation) -> Verdict:
    if observation.status == "crashed":
        return Verdict(spec.id, observation.layer, "fail", observation.detail, observation)
    if observation.status == "unknown":
        return Verdict(spec.id, observation.layer, "uncovered", observation.detail, observation)
    if "failure" in observation.observed:
        return _fail(spec, observation, "runtime failure is not a language result")
    if spec.same is not None:
        return _structure(spec, observation)
    if observation.layer == "contract":
        if spec.requirement == "may":
            return _may(spec, observation)
        return _defined(spec, observation, implementation)
    return _pipeline(spec, observation)


def _structure(spec: CaseSpec, observation: Observation) -> Verdict:
    actual = observation.observed.get("same")
    if observation.status == "ok" and actual is spec.same:
        return _pass(spec, observation)
    return _fail(spec, observation, f"same={actual}, expected {spec.same}")


def _pipeline(spec: CaseSpec, observation: Observation) -> Verdict:
    if observation.layer == "syntax":
        accepted = observation.status == "ok"
        wanted = spec.stop != "syntax/reject"
        if accepted == wanted:
            return _pass(spec, observation)
        seen = "accept" if accepted else "reject"
        expected = "accept" if wanted else "reject"
        return _fail(spec, observation, f"ohm {seen}, expected {expected}")
    if observation.layer == "static":
        if spec.stop == "static/reject":
            if observation.status == "rejected":
                return _pass(spec, observation)
            return _fail(spec, observation, "expected static rejection")
        if observation.status == "rejected":
            return _fail(spec, observation, observation.detail or "expected static acceptance")
        binding = _binding(spec, observation)
        if binding is None and any(item.unused_effects is not None for item in spec.bindings):
            return _fail(spec, observation, "missing static binding for unused_effects")
        if binding is not None and binding.type_name is not None:
            actual = observation.observed.get("type")
            if actual != binding.type_name:
                return _fail(spec, observation, f"{binding.name}: {actual} != {binding.type_name}")
            if binding.unused_effects is not None:
                unused = observation.observed.get("unused_effects")
                if unused != list(binding.unused_effects):
                    return _fail(
                        spec, observation, f"{binding.name}: unexpected unused_effects {unused!r}"
                    )
        return _pass(spec, observation)
    if observation.layer == "dynamic":
        if spec.stop != "dynamic/ok" or observation.status != "ok":
            return _fail(spec, observation, "expected successful evaluation of a dynamic case")
        binding = _binding(spec, observation)
        if binding is None or binding.value is None:
            return _fail(spec, observation, "missing dynamic binding")
        actual = observation.observed.get("value")
        if not isinstance(actual, str) or actual != binding.value:
            return _fail(spec, observation, f"{binding.name}: {actual!r} != {binding.value!r}")
        return _pass(spec, observation)
    return _fail(spec, observation, f"{observation.layer} is not part of {spec.stop}")


def _binding(spec: CaseSpec, observation: Observation) -> Binding | None:
    name = observation.observed.get("binding")
    if isinstance(name, str):
        for item in spec.bindings:
            if item.name == name:
                return item
        return None
    if len(spec.bindings) == 1:
        return spec.bindings[0]
    return None


def _may(spec: CaseSpec, observation: Observation) -> Verdict:
    token = _token(observation)
    if token in spec.allowed:
        return _pass(spec, observation)
    return _fail(spec, observation, f"{token} not in {spec.allowed}")


def _defined(spec: CaseSpec, observation: Observation, implementation: Implementation) -> Verdict:
    if spec.choice is None:
        return _fail(spec, observation, "implementation-defined case needs choice")
    if spec.choice not in implementation.choices:
        return _fail(spec, observation, f"{implementation.name} missing choice {spec.choice}")
    declared = implementation.choices[spec.choice]
    token = _token(observation)
    if token == declared:
        return _pass(spec, observation)
    return _fail(spec, observation, f"{token} != declared {declared}")


def _token(observation: Observation) -> object:
    observed = observation.observed
    for key in ("choice", "value", "type", "same", "accepted"):
        if key in observed:
            return observed[key]
    return observation.status


def _pass(spec: CaseSpec, observation: Observation) -> Verdict:
    return Verdict(spec.id, observation.layer, "pass", "", observation)


def _fail(spec: CaseSpec, observation: Observation, detail: str) -> Verdict:
    status: VerdictStatus = "fail"
    return Verdict(spec.id, observation.layer, status, detail, observation)

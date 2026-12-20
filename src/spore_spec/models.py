from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

type Layer = Literal["syntax", "static", "dynamic", "contract"]
type Stop = Literal[
    "syntax/reject",
    "syntax/accept",
    "syntax/structure",
    "static/reject",
    "static/accept",
    "dynamic/ok",
]
type Requirement = Literal["must", "may", "implementation-defined"]
type VerdictStatus = Literal["pass", "fail", "uncovered"]
type ObservationStatus = Literal["ok", "rejected", "unknown", "crashed"]
type ClaimKind = Literal["accept", "structure", "type", "value", "choice"]
type RuleStatus = Literal["checked", "documented"]
LAYERS: tuple[Layer, ...] = ("syntax", "static", "dynamic", "contract")
OBSERVATION_STATUSES: tuple[ObservationStatus, ...] = ("ok", "rejected", "unknown", "crashed")
CLAIM_KINDS: tuple[ClaimKind, ...] = ("accept", "structure", "type", "value", "choice")
REQUIREMENTS: tuple[Requirement, ...] = ("must", "may", "implementation-defined")


class CaseLoadError(Exception):
    pass


@dataclass(frozen=True, slots=True)
class Rule:
    id: str
    layer: Layer
    status: RuleStatus
    summary: str
    doc: str


@dataclass(frozen=True, slots=True)
class Binding:
    name: str
    type_name: str | None = None
    value: str | None = None


@dataclass(frozen=True, slots=True)
class CaseSpec:
    id: str
    stop: Stop
    sources: tuple[Path, ...]
    requirement: Requirement = "must"
    rules: tuple[str, ...] = ()
    bindings: tuple[Binding, ...] = ()
    same: bool | None = None
    allowed: tuple[str, ...] = ()
    choice: str | None = None
    consistency: str | None = None
    context: tuple[tuple[str, str], ...] = ()

    @property
    def layer(self) -> Layer:
        head, _, _ = self.stop.partition("/")
        if head == "syntax":
            return "syntax"
        if head == "static":
            return "static"
        if head == "dynamic":
            return "dynamic"
        raise AssertionError(self.stop)


@dataclass(frozen=True, slots=True)
class Implementation:
    name: str
    version: str
    choices: dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class Observation:
    case_id: str
    layer: Layer
    status: ObservationStatus
    observed: dict[str, object]
    source_sha256: str
    grammar_sha256: str
    checker_name: str
    checker_revision: str
    rules: tuple[str, ...] = ()
    detail: str = ""
    kind: ClaimKind | None = None
    binding: str | None = None

    @property
    def claim_kind(self) -> ClaimKind:
        if self.kind is not None:
            return self.kind
        if "choice" in self.observed:
            return "choice"
        if "same" in self.observed:
            return "structure"
        if "type" in self.observed:
            return "type"
        if "value" in self.observed:
            return "value"
        return "accept"

    @property
    def binding_name(self) -> str | None:
        if self.binding is not None:
            return self.binding
        name = self.observed.get("binding")
        return name if isinstance(name, str) else None


@dataclass(frozen=True, slots=True)
class Verdict:
    case_id: str
    layer: Layer
    status: VerdictStatus
    detail: str = ""
    observation: Observation | None = None

from __future__ import annotations

import json
import tomllib
from collections.abc import Iterator, Sequence
from pathlib import Path
from typing import Any

from spore_spec import paths
from spore_spec.catalog import (
    digest_files,
    grammar_digest,
    load_cases,
    load_rules,
)
from spore_spec.conformance.verdict import judge
from spore_spec.models import CaseLoadError, CaseSpec, Implementation, Layer, Observation, Verdict


def load_implementation(name: str, root: Path | None = None) -> Implementation:
    base = paths.IMPLEMENTATIONS_DIR if root is None else root
    path = base / f"{name}.toml"
    if not path.is_file():
        raise CaseLoadError(f"missing implementation catalog {path}")
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    choices = {str(key): str(value) for key, value in data.get("choices", {}).items()}
    rules = load_rules()
    for key in choices:
        if key not in rules or rules[key].layer != "contract":
            raise CaseLoadError(f"{path}: unknown implementation choice {key}")
    return Implementation(name=str(data["name"]), version=str(data["version"]), choices=choices)


def evidence_path(observation: Observation, root: Path | None = None) -> Path:
    base = paths.EVIDENCE_DIR if root is None else root
    return base / observation.layer / observation.case_id / f"{observation.checker_name}.json"


def record_observation(observation: Observation, root: Path | None = None) -> str:
    base = paths.EVIDENCE_DIR if root is None else root
    path = evidence_path(observation, base)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = _load_payload(path)
    records = payload.setdefault("observations", [])
    key = _dedup_key(observation)
    for record in records:
        if _dedup_key(_from_record(record)) == key:
            revisions = record.setdefault("confirmed_revisions", [])
            if observation.checker_revision not in revisions:
                revisions.append(observation.checker_revision)
            record["stale"] = False
            _write_payload(path, payload)
            return "exists"
        if (
            record.get("claim", {}).get("layer") == observation.layer
            and record.get("subject", {}).get("case") == observation.case_id
            and record.get("checker", {}).get("name") == observation.checker_name
        ):
            record["stale"] = True
    records.append(_to_record(observation))
    _write_payload(path, payload)
    return "new"


def record_passing(verdicts: Sequence[Verdict], root: Path | None = None) -> tuple[int, int]:
    base = paths.EVIDENCE_DIR if root is None else root
    created = 0
    existing = 0
    for verdict in verdicts:
        if verdict.status != "pass" or verdict.observation is None:
            continue
        if record_observation(verdict.observation, base) == "new":
            created += 1
        else:
            existing += 1
    return created, existing


def collect_evidence_paths(items: Sequence[Path]) -> list[Path]:
    files: list[Path] = []
    for path in items:
        if not path.exists():
            raise FileNotFoundError(path)
        if path.is_dir():
            files.extend(sorted(path.glob("**/*.json")))
            continue
        files.append(path)
    return files


def list_evidence_files(root: Path | None = None) -> list[Path]:
    base = paths.EVIDENCE_DIR if root is None else root
    if not base.exists():
        return []
    return sorted(base.glob("*/*/*.json"))


def iter_evidence_verdicts(
    files: Sequence[Path],
    *,
    cases: list[CaseSpec] | None = None,
    implementations_root: Path | None = None,
) -> Iterator[Verdict]:
    specs = {item.id: item for item in (cases if cases is not None else load_cases())}
    implementations: dict[str, Implementation] = {}
    grammar_sha = grammar_digest()
    impl_root = paths.IMPLEMENTATIONS_DIR if implementations_root is None else implementations_root
    for path in files:
        yield from _iter_file_verdicts(path, specs, implementations, grammar_sha, impl_root)


def check_evidence_files(
    files: list[Path],
    *,
    cases: list[CaseSpec] | None = None,
    implementations_root: Path | None = None,
) -> list[Verdict]:
    return list(
        iter_evidence_verdicts(files, cases=cases, implementations_root=implementations_root)
    )


def _iter_file_verdicts(
    path: Path,
    specs: dict[str, CaseSpec],
    implementations: dict[str, Implementation],
    grammar_sha: str,
    impl_root: Path,
) -> Iterator[Verdict]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    records = payload.get("observations")
    if not isinstance(records, list) or not records:
        yield Verdict(path.name, _layer_of(path), "fail", "missing observations")
        return
    for index, record in enumerate(records):
        yield _verdict_for_record(
            path, index, record, specs, implementations, grammar_sha, impl_root
        )


def _verdict_for_record(
    path: Path,
    index: int,
    record: dict[str, Any],
    specs: dict[str, CaseSpec],
    implementations: dict[str, Implementation],
    grammar_sha: str,
    impl_root: Path,
) -> Verdict:
    try:
        observation = _from_record(record)
    except (KeyError, TypeError, ValueError) as error:
        return Verdict(path.name, _layer_of(path), "fail", f"{index}: invalid record ({error})")
    spec = specs.get(observation.case_id)
    if spec is None:
        return Verdict(
            observation.case_id,
            observation.layer,
            "fail",
            f"unknown case {observation.case_id}",
            observation,
        )
    source_sha = digest_files(spec.sources)
    if observation.source_sha256 != source_sha or observation.grammar_sha256 != grammar_sha:
        return Verdict(spec.id, observation.layer, "uncovered", "stale hashes", observation)
    name = observation.checker_name
    if name not in implementations:
        implementations[name] = load_implementation(name, impl_root)
    return judge(spec, observation, implementations[name])


def _layer_of(path: Path) -> Layer:
    name = path.parent.parent.name
    match name:
        case "syntax" | "static" | "dynamic" | "contract":
            return name
        case _:
            return "syntax"


def _to_record(observation: Observation) -> dict[str, Any]:
    return {
        "subject": {
            "case": observation.case_id,
            "source_sha256": observation.source_sha256,
            "grammar_sha256": observation.grammar_sha256,
        },
        "claim": {
            "layer": observation.layer,
            "kind": observation.claim_kind,
            "binding": None,
        },
        "result": {
            "status": observation.status,
            "observed": observation.observed,
            "rules": list(observation.rules),
        },
        "checker": {
            "name": observation.checker_name,
            "revision": observation.checker_revision,
        },
        "confirmed_revisions": [observation.checker_revision],
        "stale": False,
    }


def _from_record(record: dict[str, Any]) -> Observation:
    subject = record["subject"]
    claim = record["claim"]
    result = record["result"]
    checker = record["checker"]
    observed = result.get("observed") or {}
    if not isinstance(observed, dict):
        raise TypeError("observed must be an object")
    binding = claim.get("binding")
    if binding:
        observed = dict(observed)
        observed.setdefault("binding", binding)
    return Observation(
        case_id=str(subject["case"]),
        layer=claim["layer"],
        status=result["status"],
        observed=observed,
        source_sha256=str(subject["source_sha256"]),
        grammar_sha256=str(subject["grammar_sha256"]),
        checker_name=str(checker["name"]),
        checker_revision=str(checker["revision"]),
        rules=tuple(str(item) for item in result.get("rules", [])),
    )


def _dedup_key(observation: Observation) -> tuple[object, ...]:
    return (
        observation.case_id,
        observation.layer,
        observation.source_sha256,
        observation.claim_kind,
        observation.status,
        json.dumps(observation.observed, sort_keys=True),
        observation.checker_name,
    )


def _load_payload(path: Path) -> dict[str, Any]:
    if not path.exists():
        return {"observations": []}
    return json.loads(path.read_text(encoding="utf-8"))


def _write_payload(path: Path, payload: dict[str, Any]) -> None:
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

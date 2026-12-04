from __future__ import annotations

import json
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Annotated, Any

import typer

from spore_spec.catalog import case_catalog
from spore_spec.conformance.evidence import (
    check_evidence_files,
    collect_evidence_paths,
    list_evidence_files,
    record_passing,
)
from spore_spec.conformance.progress import (
    compare_status,
    load_progress_report,
    load_recorded_status,
    write_status,
)
from spore_spec.conformance.verdict import failed
from spore_spec.display import Reporter, console
from spore_spec.models import LAYERS, CaseLoadError, Verdict
from spore_spec.paths import status_file

from . import usage_error

app = typer.Typer(no_args_is_help=True, pretty_exceptions_enable=False)

_DETAIL_LIMIT = 12


def _report_verdicts(
    title: str, verdicts: Sequence[Verdict], extra: str | None = None, *, started: float
) -> int:
    reporter = Reporter(title, len(verdicts))
    layer = None
    for verdict in verdicts:
        if verdict.layer != layer:
            reporter.start_group(verdict.layer, detail=len(verdicts) <= _DETAIL_LIMIT)
            layer = verdict.layer
        reporter.current(verdict.case_id)
        reporter.outcome(
            verdict.status,
            nodeid=f"{verdict.layer}::{verdict.case_id}",
            name=verdict.case_id,
            detail=verdict.detail,
        )
    reporter.finish(extra=extra, elapsed=time.perf_counter() - started)
    return 1 if failed(verdicts) else 0


def run_conform_check(paths: Sequence[Path]) -> int:
    started = time.perf_counter()
    files = collect_evidence_paths(paths) if paths else list_evidence_files()
    if not files:
        Reporter("conform session starts", 0).finish(elapsed=time.perf_counter() - started)
        return 0
    verdicts = check_evidence_files(files)
    return _report_verdicts("conform session starts", verdicts, started=started)


def run_conform_record(paths: Sequence[Path]) -> int:
    started = time.perf_counter()
    files = collect_evidence_paths(paths)
    if not files:
        raise ValueError("no evidence files to record")
    verdicts = check_evidence_files(files)
    extra = None
    if not failed(verdicts):
        created, existing = record_passing(verdicts)
        extra = f"evidence: {created} new, {existing} already present"
    return _report_verdicts("conform session starts", verdicts, extra=extra, started=started)


def run_progress(report: Path, write: bool, examples: Path) -> int:
    started = time.perf_counter()
    name, current = load_progress_report(report, examples)
    path = status_file(name)
    reporter = Reporter("progress session starts", len(current) * len(LAYERS))
    for example, layers in current.items():
        reporter.start_group(example, detail=True)
        for layer in LAYERS:
            reporter.current(layer)
            reporter.outcome(layers[layer], name=layer)
    extra = None
    recorded = load_recorded_status(path)
    problems = compare_status(current, recorded)
    if write and not problems:
        write_status(current, path)
        extra = f"wrote {path.as_posix()}"
    elif not write and not path.exists():
        problems.append(f"missing progress baseline {path.as_posix()}; use --write to create it")
    for item in problems:
        reporter.add_failure(item)
    reporter.finish(extra=extra, elapsed=time.perf_counter() - started)
    return 1 if reporter.failures else 0


def _claim_label(claim: dict[str, Any]) -> str:
    kind = str(claim.get("kind"))
    extra = claim.get("binding") or claim.get("choice") or claim.get("expect") or ""
    if extra:
        return f"{kind}:{extra}"
    return kind


@app.command("list")
def list_cases(
    as_json: Annotated[bool, typer.Option("--json", help="print the case catalog as JSON")] = False,
) -> None:
    """print the case catalog for an implementation runner"""
    try:
        catalog = case_catalog()
    except CaseLoadError as error:
        usage_error(error)
    if as_json:
        console.print_json(data=catalog)
        return
    for item in catalog["cases"]:
        claims = item["claims"]
        summary = ", ".join(_claim_label(claim) for claim in claims)
        console.print(f"{item['stop']:<18} {item['id']:<48} {summary}".rstrip())


@app.command()
def check(paths: Annotated[list[Path] | None, typer.Argument()] = None) -> None:
    """judge implementation observations against cases"""
    try:
        raise typer.Exit(run_conform_check(paths or []))
    except (CaseLoadError, FileNotFoundError, json.JSONDecodeError, OSError) as error:
        usage_error(error)


@app.command()
def record(paths: Annotated[list[Path], typer.Argument()]) -> None:
    """record observations that do not contradict cases"""
    try:
        raise typer.Exit(run_conform_record(paths))
    except (CaseLoadError, FileNotFoundError, json.JSONDecodeError, OSError, ValueError) as error:
        usage_error(error)


@app.command()
def progress(
    report: Annotated[Path, typer.Argument(help="compiler progress JSON")],
    examples: Annotated[
        Path,
        typer.Option(
            "--examples",
            exists=True,
            file_okay=False,
            help="directory defining the complete example set",
        ),
    ],
    write: Annotated[
        bool, typer.Option("--write", help="update spec/conformance/progress/<impl>.toml")
    ] = False,
) -> None:
    """compare example-layer progress against the recorded ratchet"""
    try:
        raise typer.Exit(run_progress(report, write, examples))
    except (FileNotFoundError, json.JSONDecodeError, OSError, ValueError) as error:
        usage_error(error)


def main() -> None:
    app()

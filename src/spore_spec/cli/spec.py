from __future__ import annotations

import time
from collections import Counter
from pathlib import Path
from typing import Annotated

import typer

from spore_spec.display import Reporter
from spore_spec.models import CaseLoadError, CaseSpec
from spore_spec.ohm import OhmError
from spore_spec.paths import CONTRACTS_DIR, example_files
from spore_spec.syntax import (
    iter_binding_items,
    iter_case_items,
    iter_header_items,
    iter_module_items,
    iter_shape_items,
)

from . import usage_error

app = typer.Typer(no_args_is_help=True, pretty_exceptions_enable=False)

_DETAIL_LIMIT = 12
_STRICT_HEADER_RULES = {
    "S-where",
    "S-record-projection",
    "S-receiver-scope",
    "S-type-item-membership",
    "S-implicit-parameter",
    "S-field-unique",
}


def _header_checks(specs: list[CaseSpec]) -> list[tuple[Path, str]]:
    checks: list[tuple[Path, str]] = []
    seen: set[Path] = set()
    for spec in specs:
        if spec.layer == "static":
            rules = set(spec.rules)
            strict = bool(
                _STRICT_HEADER_RULES.intersection(rules)
                or (
                    "S-purity" in rules
                    and (
                        spec.stop == "static/accept" or rules <= {"S-purity", "S-erased-parameter"}
                    )
                )
                or ("S-task" in rules and (spec.stop == "static/accept" or rules <= {"S-task"}))
                or (
                    "S-default-match" in rules
                    and spec.stop == "static/reject"
                    and rules <= {"S-default-match"}
                )
            )
            if strict:
                expected = "rejected" if spec.stop == "static/reject" else "ok"
                checks.append((spec.sources[0], expected))
                seen.add(spec.sources[0])
            elif spec.stop == "static/accept" and spec.sources[0] not in seen:
                checks.append((spec.sources[0], "not_rejected"))
                seen.add(spec.sources[0])
        elif spec.stop == "dynamic/ok" and spec.sources[0] not in seen:
            checks.append((spec.sources[0], "not_rejected"))
            seen.add(spec.sources[0])
    return checks


@app.callback()
def _root() -> None:
    """case and suite integrity"""


def run_spec_check(*, write: bool = False, examples: Path | None = None) -> int:
    started = time.perf_counter()
    shape, specs = iter_shape_items()
    headers = _header_checks(specs)
    # Core contracts are signature stubs; elaboration may stay unknown, never rejected.
    contracts = [(path, "not_rejected") for path in sorted(CONTRACTS_DIR.glob("*.sp"))]
    bindings_count = sum(1 for spec in specs if spec.bindings)
    sources = example_files(examples) if examples is not None else []
    total = len(shape) + len(specs) + len(headers) + len(contracts) + bindings_count + len(sources)
    reporter = Reporter("spec session starts", total)
    try:
        if shape:
            reporter.start_group("shape", detail=True)
            for item in shape:
                reporter.current(item.name)
                reporter.outcome("fail", nodeid=item.name, name=item.name, detail=item.detail)
        sizes = Counter(spec.layer for spec in specs)
        layer = None
        for spec, item in zip(specs, iter_case_items(specs, write=write), strict=True):
            if spec.layer != layer:
                reporter.start_group(spec.layer, detail=sizes[spec.layer] <= _DETAIL_LIMIT)
                layer = spec.layer
            reporter.current(spec.id)
            reporter.outcome(
                item.status,
                nodeid=spec.id,
                name=spec.id,
                detail=item.detail,
                word=item.word,
            )
        for group, items, group_size in (
            ("headers", iter_header_items(headers), len(headers)),
            ("contracts", iter_header_items(contracts), len(contracts)),
            ("bindings", iter_binding_items(specs), bindings_count),
            ("examples", iter_module_items(sources), len(sources)),
        ):
            for index, item in enumerate(items):
                if index == 0:
                    reporter.start_group(group, detail=group_size <= _DETAIL_LIMIT)
                reporter.current(item.name)
                reporter.outcome(
                    item.status,
                    nodeid=item.name,
                    name=item.name,
                    detail=item.detail,
                    word=item.word,
                )
        reporter.finish(elapsed=time.perf_counter() - started)
        return 1 if reporter.failures else 0
    except Exception:
        reporter.abort()
        raise


@app.command()
def check(
    write: Annotated[
        bool,
        typer.Option("--write", help="update spec/conformance/cases/syntax/accept CST goldens"),
    ] = False,
    examples: Annotated[
        Path | None,
        typer.Option(
            "--examples",
            exists=True,
            file_okay=False,
            help="also check an external .sp example directory",
        ),
    ] = None,
) -> None:
    """verify rules, cases, grammar, headers, core contracts, bindings, and optional examples"""
    try:
        raise typer.Exit(run_spec_check(write=write, examples=examples))
    except (CaseLoadError, OhmError, OSError, ValueError) as error:
        usage_error(error)


@app.command()
def check_headers(source: Annotated[Path, typer.Argument(exists=True, dir_okay=False)]) -> None:
    """Check local type, case and callable headers in one Spore source file."""
    try:
        item = next(iter_header_items([(source, "ok")]))
    except (OhmError, OSError) as error:
        usage_error(error)
    typer.echo(f"{source}: {item.word}")
    if item.detail:
        typer.echo(item.detail)
    if item.status == "fail":
        raise typer.Exit(3 if item.word == "unknown" else 1)


def main() -> None:
    app()

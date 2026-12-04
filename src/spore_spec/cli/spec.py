from __future__ import annotations

import time
from collections import Counter
from pathlib import Path
from typing import Annotated

import typer

from spore_spec.display import Reporter
from spore_spec.models import CaseLoadError
from spore_spec.ohm import OhmError
from spore_spec.paths import ROOT, example_files
from spore_spec.syntax import (
    guide_sources,
    iter_case_items,
    iter_example_items,
    iter_guide_items,
    iter_shape_items,
)

from . import usage_error

app = typer.Typer(no_args_is_help=True, pretty_exceptions_enable=False)

_DETAIL_LIMIT = 12


@app.callback()
def _root() -> None:
    """case and suite integrity"""


def run_spec_check(*, write: bool = False, examples: Path | None = None) -> int:
    started = time.perf_counter()
    shape, specs = iter_shape_items()
    sources = example_files(examples) if examples is not None else []
    guide = guide_sources(ROOT / "spec/guide.md")
    reporter = Reporter("spec session starts", len(shape) + len(specs) + len(sources) + len(guide))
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
        if sources:
            reporter.start_group("examples", detail=True)
            for item in iter_example_items(sources):
                reporter.current(item.name)
                reporter.outcome(
                    item.status,
                    nodeid=item.name,
                    name=item.name,
                    detail=item.detail,
                    word=item.word,
                )
        reporter.start_group("guide", detail=True)
        for item in iter_guide_items(guide):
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
    """verify cases, grammar, guide modules, and optional external examples"""
    try:
        raise typer.Exit(run_spec_check(write=write, examples=examples))
    except (CaseLoadError, OhmError, OSError, ValueError) as error:
        usage_error(error)


def main() -> None:
    app()

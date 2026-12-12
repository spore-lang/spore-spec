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
    iter_guide_items,
    iter_header_items,
    iter_module_items,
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
    headers = [
        (spec.sources[0], "rejected" if spec.stop == "static/reject" else "ok")
        for spec in specs
        if spec.layer == "static" and "S-where" in spec.rules
    ]
    stdlib_dir = ROOT / "spec/stdlib"
    required = {stdlib_dir / name for name in ("builtin.sp", "cubical.sp", "os.sp")}
    stdlib = sorted(required.union(stdlib_dir.rglob("*.sp")))
    sources = example_files(examples) if examples is not None else []
    guide = guide_sources(ROOT / "spec/guide.md")
    total = len(shape) + len(specs) + len(headers) + len(stdlib) + len(sources) + len(guide)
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
        for group, items in (
            ("headers", iter_header_items(headers)),
            ("stdlib", iter_module_items(stdlib, require_docstrings=True)),
            ("examples", iter_module_items(sources)),
            ("guide", iter_guide_items(guide)),
        ):
            for index, item in enumerate(items):
                if index == 0:
                    reporter.start_group(group, detail=True)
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
    """verify cases, grammar, headers, standard library, guide modules, and optional examples"""
    try:
        raise typer.Exit(run_spec_check(write=write, examples=examples))
    except (CaseLoadError, OhmError, OSError, ValueError) as error:
        usage_error(error)


@app.command()
def check_headers(source: Annotated[Path, typer.Argument(exists=True, dir_okay=False)]) -> None:
    """Check local type and case headers in one Spore source file."""
    try:
        item = next(iter_header_items([(source, "ok")]))
    except (OhmError, OSError) as error:
        usage_error(error)
    typer.echo(f"{source}: {item.word}")
    if item.status == "fail":
        typer.echo(item.detail)
        raise typer.Exit(3 if item.word == "unknown" else 1)


def main() -> None:
    app()

from __future__ import annotations

import json
import time
from collections import Counter
from dataclasses import asdict
from pathlib import Path
from typing import Annotated, Literal

import typer

from spore_spec.catalog import load_cases
from spore_spec.display import Reporter
from spore_spec.documentation import attach_evidence, read_reference, stdlib_files
from spore_spec.models import CaseLoadError
from spore_spec.ohm import OhmError
from spore_spec.paths import ROOT, example_files
from spore_spec.reference import render_html, render_text
from spore_spec.syntax import (
    guide_sources,
    iter_case_items,
    iter_guide_items,
    iter_header_items,
    iter_module_items,
    iter_shape_items,
    iter_stdlib_items,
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
    stdlib = stdlib_files(ROOT)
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
            ("stdlib", iter_stdlib_items(stdlib, specs)),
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


@app.command()
def docs(
    name: Annotated[str | None, typer.Argument(help="Public name or unique suffix")] = None,
    format: Annotated[Literal["text", "json", "html"], typer.Option("--format", "-f")] = "text",
    output: Annotated[Path | None, typer.Option("--output", "-o", dir_okay=False)] = None,
) -> None:
    """Look up a public declaration or build the standard library reference."""
    try:
        cases = load_cases()
        ref, problems = read_reference(stdlib_files(ROOT), cases)
        if problems:
            raise ValueError(
                "\n".join(f"{p}: {m}" for p, errors in problems.items() for m in errors)
            )
        attach_evidence(ref, cases)
        entry = ref.lookup(name) if name else None
        if format == "json":
            if entry:
                ref.entries = {entry.name: entry}
                ref.examples = {key: ref.examples[key] for key in entry.examples}
            result = json.dumps(asdict(ref), ensure_ascii=False, indent=2)
        elif format == "html":
            result = render_html(ref, entry)
        else:
            result = render_text(ref, entry)
        if output:
            output.write_text(result + "\n", encoding="utf-8")
        else:
            typer.echo(result)
    except (CaseLoadError, OhmError, OSError, ValueError) as error:
        usage_error(error)


def main() -> None:
    app()

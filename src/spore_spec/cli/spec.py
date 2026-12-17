from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Annotated, Literal

import typer

from spore_spec.catalog import load_cases
from spore_spec.display import Reporter
from spore_spec.documentation import attach_evidence, language_tag, read_reference, stdlib_files
from spore_spec.localization import Library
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
        if spec.layer == "static"
        and (
            {
                "S-where",
                "S-record-projection",
                "S-receiver-scope",
                "S-type-item-membership",
                "S-implicit-parameter",
            }.intersection(spec.rules)
            or (
                "S-purity" in spec.rules
                and (
                    spec.stop == "static/accept"
                    or set(spec.rules) <= {"S-purity", "S-erased-parameter"}
                )
            )
            or (
                "S-task" in spec.rules
                and (spec.stop == "static/accept" or set(spec.rules) <= {"S-task"})
            )
        )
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


@app.command()
def docs(
    name: Annotated[str | None, typer.Argument(help="Public name or unique suffix")] = None,
    format: Annotated[
        Literal["text", "json", "html", "report", "review"], typer.Option("--format", "-f")
    ] = "text",
    output: Annotated[Path | None, typer.Option("--output", "-o", dir_okay=False)] = None,
    language: Annotated[
        list[str] | None,
        typer.Option(
            "--language", "-l", help="Ordered language preferences. Repeat for alternatives."
        ),
    ] = None,
    ui: Annotated[
        str | None, typer.Option(help="Interface language, independent of prose.")
    ] = None,
    strict: Annotated[bool, typer.Option(help="Require complete, exact translations.")] = False,
    baseline: Annotated[
        Path | None,
        typer.Option(exists=True, dir_okay=False, help="Previous review JSON to compare."),
    ] = None,
) -> None:
    """Look up a public declaration or build the standard library reference."""
    try:
        cases = load_cases()
        paths = stdlib_files(ROOT)
        ref, problems = read_reference(paths, cases)
        if problems:
            raise ValueError(
                "\n".join(f"{p}: {m}" for p, errors in problems.items() for m in errors)
            )
        attach_evidence(ref, cases)
        entry = ref.lookup(name) if name else None
        if baseline and format != "review":
            raise ValueError("--baseline requires --format review")
        if entry and format in {"review", "report"}:
            raise ValueError("review and report apply to the whole library")
        languages = [language_tag(tag) for tag in language or []]
        library = Library(ref, paths[0].parent)
        view = library.read(languages, ui)
        incomplete = []
        if strict or format == "report":
            report = library.report(languages)
            incomplete = [tag for tag, info in report.items() if not info["complete"]]
        if strict and incomplete and format != "report":
            raise ValueError("incomplete translations: " + ", ".join(incomplete))
        if format == "report":
            result = json.dumps(report, ensure_ascii=False, indent=2)
        elif format == "review":
            old = json.loads(baseline.read_text(encoding="utf-8")) if baseline else None
            result = json.dumps(library.review(old), ensure_ascii=False, indent=2)
        elif format == "json":
            data = library.export(view if languages else None, entry)
            result = json.dumps(data, ensure_ascii=False, indent=2)
        elif format == "html":
            alternatives = [
                library.read([tag], ui)
                for tag in [ref.source_language, *ref.translations]
                if [tag] != (languages or [ref.source_language])
            ]
            result = render_html(view.ref, entry, view, alternatives)
        else:
            result = render_text(view.ref, entry, view)
        if output and (
            output.resolve().is_relative_to(paths[0].parent.resolve())
            or (baseline and baseline.resolve() == output.resolve())
        ):
            raise ValueError("choose an output outside the standard library and baseline")
        if output:
            output.write_text(result + "\n", encoding="utf-8")
        else:
            typer.echo(result)
        if strict and incomplete:
            raise ValueError("incomplete translations: " + ", ".join(incomplete))
    except (CaseLoadError, OhmError, OSError, ValueError) as error:
        usage_error(error)


def main() -> None:
    app()

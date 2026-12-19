from __future__ import annotations

import json
import tomllib
from pathlib import Path

import pytest
from typer.testing import CliRunner

from spore_spec import paths
from spore_spec.cli.conform import app
from spore_spec.conformance import progress
from spore_spec.models import LAYERS

runner = CliRunner()


@pytest.fixture
def workspace(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    examples = tmp_path / "examples"
    examples.mkdir()
    for name in ("kept", "added"):
        (examples / f"{name}.sp").write_text("static value = 1;\n")
    monkeypatch.setattr(paths, "STATUS_DIR", tmp_path / "progress")
    return tmp_path


def report_file(workspace: Path, examples: object) -> Path:
    report = workspace / "report.json"
    report.write_text(
        json.dumps({"checker": {"name": "tester", "revision": "v2"}, "examples": examples})
    )
    return report


def baseline(examples: dict[str, dict[str, str]]) -> Path:
    path = paths.status_file("tester")
    progress.write_status(examples, path)
    return path


def test_first_report_requires_explicit_write(workspace: Path) -> None:
    report = report_file(workspace, {"kept": {"syntax": "fail"}, "added": {}})
    path = paths.status_file("tester")
    checked = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples")]
    )
    assert checked.exit_code == 1
    assert not path.exists()

    written = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert written.exit_code == 0
    recorded = tomllib.loads(path.read_text())["examples"]
    assert recorded == {
        "kept": {
            "syntax": "fail",
            "static": "uncovered",
            "dynamic": "uncovered",
            "contract": "uncovered",
        },
        "added": dict.fromkeys(LAYERS, "uncovered"),
    }


@pytest.mark.parametrize("layer", LAYERS)
def test_regression_rejects_the_entire_write(workspace: Path, layer: str) -> None:
    old: dict[str, dict[str, str]] = {
        "kept": dict.fromkeys(LAYERS, "pass"),
        "added": dict.fromkeys(LAYERS, "uncovered"),
    }
    path = baseline(old)
    before = path.read_bytes()
    current = {
        "kept": {**old["kept"], layer: "fail"},
        "added": dict.fromkeys(LAYERS, "pass"),
    }
    report = report_file(workspace, current)
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert result.exit_code == 1
    assert path.read_bytes() == before
    assert f"kept {layer}: pass -> fail" in result.stdout


@pytest.mark.parametrize(
    ("old", "new", "exit_code"),
    [
        ("pass", "uncovered", 1),
        ("uncovered", "fail", 1),
        ("fail", "uncovered", 0),
        ("uncovered", "pass", 0),
        ("pass", "pass", 0),
        ("fail", "fail", 0),
    ],
)
def test_progress_uses_layer_order(workspace: Path, old: str, new: str, exit_code: int) -> None:
    path = baseline(
        {"kept": dict.fromkeys(LAYERS, old), "added": dict.fromkeys(LAYERS, "uncovered")}
    )
    before = path.read_bytes()
    report = report_file(workspace, {"kept": dict.fromkeys(LAYERS, new), "added": {}})
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert result.exit_code == exit_code
    if exit_code:
        assert path.read_bytes() == before
    else:
        assert tomllib.loads(path.read_text())["examples"]["kept"] == dict.fromkeys(LAYERS, new)


def test_update_adds_and_removes_examples(workspace: Path) -> None:
    path = baseline(
        {"kept": dict.fromkeys(LAYERS, "uncovered"), "removed": dict.fromkeys(LAYERS, "pass")}
    )
    current = {"kept": dict.fromkeys(LAYERS, "pass"), "added": dict.fromkeys(LAYERS, "fail")}
    report = report_file(workspace, current)
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert result.exit_code == 0
    assert tomllib.loads(path.read_text())["examples"] == current


@pytest.mark.parametrize(("status", "exit_code"), [("pass", 0), ("fail", 1)])
def test_progress_check_keeps_the_baseline(workspace: Path, status: str, exit_code: int) -> None:
    path = baseline(
        {"kept": dict.fromkeys(LAYERS, "uncovered"), "added": dict.fromkeys(LAYERS, "uncovered")}
    )
    before = path.read_bytes()
    report = report_file(workspace, {"kept": dict.fromkeys(LAYERS, status), "added": {}})
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples")]
    )
    assert result.exit_code == exit_code
    assert path.read_bytes() == before


@pytest.mark.parametrize(
    "examples",
    [
        {"kept": {}},
        {"kept": {}, "added": {}, "unexpected": {}},
        {"kept": {"syntax": "invalid"}, "added": {}},
        {"kept": {"statik": "pass"}, "added": {}},
        {"kept": [], "added": {}},
    ],
)
def test_invalid_report_cannot_replace_the_baseline(workspace: Path, examples: object) -> None:
    path = baseline({"kept": dict.fromkeys(LAYERS, "pass"), "added": dict.fromkeys(LAYERS, "pass")})
    before = path.read_bytes()
    report = report_file(workspace, examples)
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert result.exit_code == 2
    assert path.read_bytes() == before


def test_progress_rejects_unsafe_checker_name(workspace: Path) -> None:
    report = workspace / "traversal.json"
    report.write_text(
        json.dumps(
            {
                "checker": {"name": "../escape", "revision": "v1"},
                "examples": {"kept": {}, "added": {}},
            }
        )
    )
    result = runner.invoke(
        app, ["progress", str(report), "--examples", str(workspace / "examples"), "--write"]
    )
    assert result.exit_code == 2
    assert "invalid checker.name" in result.stdout


def test_progress_requires_an_explicit_nonempty_example_directory(workspace: Path) -> None:
    path = baseline({"kept": dict.fromkeys(LAYERS, "pass")})
    before = path.read_bytes()
    report = report_file(workspace, {})
    missing = runner.invoke(app, ["progress", str(report), "--write"])
    assert missing.exit_code == 2
    empty = workspace / "empty"
    empty.mkdir()
    result = runner.invoke(app, ["progress", str(report), "--examples", str(empty), "--write"])
    assert result.exit_code == 2
    assert "no .sp examples" in result.stdout
    assert path.read_bytes() == before

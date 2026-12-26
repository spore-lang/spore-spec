from __future__ import annotations

import json
import subprocess
from importlib.metadata import PackageNotFoundError

from typer.testing import CliRunner

from spore_spec import display, paths
from spore_spec.catalog import case_catalog, digest_files, grammar_digest, load_cases
from spore_spec.cli import conform as conform_cli
from spore_spec.cli import spec as spec_cli
from spore_spec.cli.conform import app as conform_app
from spore_spec.cli.spec import app as spec_app
from spore_spec.models import CaseLoadError, CaseSpec
from spore_spec.ohm import node_command, parse_file

runner = CliRunner()


def test_report_identifies_source_tree_without_installed_metadata(monkeypatch, capsys) -> None:
    def missing(name: str) -> str:
        raise PackageNotFoundError(name)

    monkeypatch.setattr(display, "version", missing)
    display.Reporter("spec", collected=0)
    assert "spore-spec (source tree)" in capsys.readouterr().out


def test_spec_check_missing_ohm_is_usage_error(monkeypatch) -> None:
    monkeypatch.setenv("NODE_BIN", "/nonexistent/node")
    result = runner.invoke(spec_app, ["check"])
    assert result.exit_code == 2


def test_check_headers_reports_syntax_static_and_unknown_separately(tmp_path) -> None:
    path = tmp_path / "module.sp"
    for source, code, detail in [
        ("type A where A: Type;", 0, "ok"),
        ("fn choose[b: Bool](x: Int) -> Int { x }", 0, "W_IMPLICIT_UNINFERABLE [10, 17)"),
        ("type A where B <: A;", 1, "E_WHERE_SUBJECT [13, 14)"),
        ("type A: B <: C;", 1, "syntax error"),
        ("type A where A: External;", 3, "E_HEADER_UNKNOWN"),
    ]:
        path.write_text(source, encoding="utf-8")
        result = runner.invoke(spec_app, ["check-headers", str(path)])
        assert result.exit_code == code, result.output
        assert detail in result.output


def test_spec_check_requires_a_static_rejection_for_where_cases(tmp_path, monkeypatch) -> None:
    empty_contracts = tmp_path / "contracts"
    empty_contracts.mkdir()
    monkeypatch.setattr(spec_cli, "CONTRACTS_DIR", empty_contracts)
    path = tmp_path / "bad.sp"
    spec = CaseSpec(id="bad", stop="static/reject", sources=(path,), rules=("S-where",))
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], [spec]))
    for source, code, detail in [
        ("type A where Other <: A;", 0, "rejected"),
        ("type A where A: Type;", 1, "expected rejected, got ok"),
        ("type A where A: External;", 1, "E_HEADER_UNKNOWN"),
        ("type A where ;", 1, "syntax error"),
    ]:
        path.write_text(source, encoding="utf-8")
        result = runner.invoke(spec_app, ["check"])
        assert result.exit_code == code, result.output
        assert "headers" in result.output
        assert detail in result.output

    application = CaseSpec(
        id="application",
        stop="static/reject",
        sources=(path,),
        rules=("S-where", "S-parameter-constraints"),
    )
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], [application]))
    path.write_text("type P; type F[T] where T <: P; static x = F[Int];", encoding="utf-8")
    assert runner.invoke(spec_app, ["check"]).exit_code == 0

    wrong_rule = CaseSpec(
        id="wrong", stop="static/reject", sources=(path,), rules=("S-structure-not-data-eq",)
    )
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], [wrong_rule]))
    path.write_text("type C; type A: C;\n", encoding="utf-8")
    result = runner.invoke(spec_app, ["check"])
    assert result.exit_code == 1, result.output
    assert "E_TYPE_UNIVERSE does not match declared rules" in result.output


def test_spec_check_uses_explicit_external_examples(tmp_path, monkeypatch) -> None:
    empty_contracts = tmp_path / "contracts"
    empty_contracts.mkdir()
    monkeypatch.setattr(spec_cli, "CONTRACTS_DIR", empty_contracts)
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], []))
    monkeypatch.chdir(tmp_path)
    examples = tmp_path / "examples"
    examples.mkdir()
    (examples / "valid.sp").write_text("static value = 1;\n")
    result = runner.invoke(spec_app, ["check", "--examples", "examples"])
    assert result.exit_code == 0, result.stdout
    assert "valid.sp" in result.stdout
    (examples / "invalid.sp").write_text("static value = ;\n")
    rejected = runner.invoke(spec_app, ["check", "--examples", "examples"])
    assert rejected.exit_code == 1
    assert "invalid.sp" in rejected.stdout
    default = runner.invoke(spec_app, ["check"])
    assert default.exit_code == 0
    assert "invalid.sp" not in default.stdout


def test_spec_check_rejects_empty_external_example_directory(tmp_path) -> None:
    result = runner.invoke(spec_app, ["check", "--examples", str(tmp_path)])
    assert result.exit_code == 2
    assert "no .sp examples" in result.stdout


def test_conform_check_missing_file_is_usage_error() -> None:
    result = runner.invoke(conform_app, ["check", "no-such-evidence.json"])
    assert result.exit_code == 2


def test_conform_check_contradiction_fails(tmp_path, monkeypatch) -> None:
    impls = tmp_path / "impls"
    impls.mkdir()
    (impls / "tester.toml").write_text(
        'name = "tester"\nversion = "0.0.1"\n[choices]\n',
        encoding="utf-8",
    )
    monkeypatch.setattr(paths, "IMPLEMENTATIONS_DIR", impls)
    spec = next(item for item in load_cases() if item.id == "equals-as-operator")
    payload = {
        "observations": [
            {
                "subject": {
                    "case": spec.id,
                    "source_sha256": digest_files(spec.sources),
                    "grammar_sha256": grammar_digest(),
                },
                "claim": {"layer": "syntax", "kind": "accept", "binding": None},
                "result": {
                    "status": "ok",
                    "observed": {"accepted": True},
                    "rules": [],
                },
                "checker": {"name": "tester", "revision": "0.0.1"},
            }
        ]
    }
    evidence = tmp_path / "bad.json"
    evidence.write_text(json.dumps(payload), encoding="utf-8")
    result = runner.invoke(conform_app, ["check", str(evidence)])
    assert result.exit_code == 1


def test_conform_check_empty_and_record_roundtrip(tmp_path, monkeypatch) -> None:
    evidence_dir = tmp_path / "evidence"
    impls = tmp_path / "impls"
    impls.mkdir()
    (impls / "tester.toml").write_text(
        'name = "tester"\nversion = "0.0.1"\n[choices]\n',
        encoding="utf-8",
    )
    monkeypatch.setattr(paths, "EVIDENCE_DIR", evidence_dir)
    monkeypatch.setattr(paths, "IMPLEMENTATIONS_DIR", impls)

    empty = runner.invoke(conform_app, ["check"])
    assert empty.exit_code == 0, empty.output

    empty_dir = tmp_path / "empty_in"
    empty_dir.mkdir()
    empty_rec = runner.invoke(conform_app, ["record", str(empty_dir)])
    assert empty_rec.exit_code == 2
    assert "no evidence files to record" in empty_rec.output

    spec = next(item for item in load_cases() if item.id == "equals-as-operator")
    payload = {
        "observations": [
            {
                "subject": {
                    "case": spec.id,
                    "source_sha256": digest_files(spec.sources),
                    "grammar_sha256": grammar_digest(),
                },
                "claim": {"layer": "syntax", "kind": "accept", "binding": None},
                "result": {"status": "rejected", "observed": {"accepted": False}, "rules": []},
                "checker": {"name": "tester", "revision": "0.0.1"},
            }
        ]
    }
    obs_file = tmp_path / "good.json"
    obs_file.write_text(json.dumps(payload), encoding="utf-8")

    first = runner.invoke(conform_app, ["record", str(obs_file)])
    assert first.exit_code == 0, first.output
    assert "1 new, 0 already present" in first.output

    second = runner.invoke(conform_app, ["record", str(obs_file)])
    assert second.exit_code == 0, second.output
    assert "0 new, 1 already present" in second.output

    checked = runner.invoke(conform_app, ["check"])
    assert checked.exit_code == 0, checked.output


def test_conform_list_text_and_error(monkeypatch) -> None:
    sample_catalog = {
        "grammar_sha256": "a" * 64,
        "cases": [
            {
                "id": "demo",
                "stop": "dynamic/ok",
                "claims": [
                    {"layer": "syntax", "kind": "accept", "expect": "accept"},
                    {"layer": "dynamic", "kind": "value", "binding": "answer"},
                    {"layer": "contract", "kind": "choice"},
                ],
            }
        ],
    }
    monkeypatch.setattr(conform_cli, "case_catalog", lambda: sample_catalog)
    listed = runner.invoke(conform_app, ["list"])
    assert listed.exit_code == 0, listed.output
    assert "dynamic/ok" in listed.output
    assert "accept:accept, value:answer, choice" in listed.output

    def _boom() -> dict[str, object]:
        raise CaseLoadError("broken catalog")

    monkeypatch.setattr(conform_cli, "case_catalog", _boom)
    broken = runner.invoke(conform_app, ["list"])
    assert broken.exit_code == 2
    assert "broken catalog" in broken.output


def test_resources_resolve_outside_the_checkout(tmp_path, monkeypatch) -> None:
    before = case_catalog()
    monkeypatch.chdir(tmp_path)
    after = runner.invoke(conform_app, ["list", "--json"])
    assert after.exit_code == 0
    catalog = json.loads(after.stdout)
    assert catalog == before
    assert catalog["cases"] and catalog["grammar_sha256"]
    first = catalog["cases"][0]
    assert {"id", "stop", "sources", "claims", "source_sha256", "grammar_sha256"} <= set(first)
    source = paths.CASES_DIR / "dynamic/ok/inc-int.sp"
    parsed = parse_file(source)
    assert parsed.accepted
    direct = subprocess.run(
        [*node_command(), str(paths.CST_SCRIPT), str(source)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert direct.returncode == 0, direct.stderr
    assert json.loads(direct.stdout) == parsed.tree

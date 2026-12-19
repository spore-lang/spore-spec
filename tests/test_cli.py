from __future__ import annotations

import json
import subprocess

from typer.testing import CliRunner

from spore_spec import paths
from spore_spec.catalog import digest_files, grammar_digest, load_cases
from spore_spec.cli import spec as spec_cli
from spore_spec.cli.conform import app as conform_app
from spore_spec.cli.spec import app as spec_app
from spore_spec.models import CaseSpec
from spore_spec.ohm import node_command, parse_file

runner = CliRunner()


def test_spec_check_missing_ohm_is_usage_error(monkeypatch) -> None:
    monkeypatch.setenv("NODE_BIN", "/nonexistent/node")
    result = runner.invoke(spec_app, ["check"])
    assert result.exit_code == 2


def test_check_headers_reports_syntax_static_and_unknown_separately(tmp_path) -> None:
    path = tmp_path / "module.sp"
    for source, code, detail in [
        ("type A where A: Type;", 0, "ok"),
        ("type C; type A: C;", 1, "E_TYPE_UNIVERSE"),
        ("type C; type A { pub static c: C = C {}; } A.c: C;", 0, "ok"),
        ("type S { field carrier: Type; as type = carrier; }", 0, "ok"),
        ("type S { pub field n: Int; refines n; }", 0, "ok"),
        ("type S { field n: Int; refines n; }", 1, "E_RECORD_FIELD"),
        ("type S { pub field n: Int; from n; }", 1, "syntax error"),
        ("type S { property x: Int = self.x; }", 1, "E_RECEIVER_SCOPE"),
        ("type S { as Type = Int; }", 1, "syntax error"),
        ("type S { as fn: Type = Int; }", 1, "E_AS_TARGET"),
        ("type A: B <: C;", 1, "syntax error"),
        ("type A where B <: A;", 1, "E_WHERE_SUBJECT [13, 14)"),
        ("type A where A: External;", 3, "E_HEADER_UNKNOWN"),
        ("fn choose[b: Bool](x: Int) -> Int { x }", 0, "W_IMPLICIT_UNINFERABLE [10, 17)"),
        ("fn empty[A]() -> List[A] { [] }", 0, "ok"),
    ]:
        path.write_text(source, encoding="utf-8")
        result = runner.invoke(spec_app, ["check-headers", str(path)])
        assert result.exit_code == code, result.output
        assert detail in result.output


def test_inference_warnings_are_independent_of_other_header_results(tmp_path) -> None:
    path = tmp_path / "families.sp"
    families = (
        "static F: [X: Type] -> Type = [X] => List[X]; "
        "static K: [Y: Type] -> Type = [Z] => Int; "
        "axiom static Abstract: [A: Type] -> Type; "
    )
    for suffix, code, detail in [
        ("static T = K[Bool];", 0, "ok"),
        ("type C; type T: C;", 1, "E_TYPE_UNIVERSE"),
        ("type T where T: External;", 3, "E_HEADER_UNKNOWN"),
    ]:
        path.write_text(families + suffix, encoding="utf-8")
        result = runner.invoke(spec_app, ["check-headers", str(path)])
        assert result.exit_code == code, result.output
        assert detail in result.output
        assert result.output.count("W_IMPLICIT_UNINFERABLE") == 1
        assert "cannot infer Y " in result.output


def test_spec_check_requires_a_static_rejection_for_where_cases(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(spec_cli, "stdlib_files", lambda _: [])
    path = tmp_path / "bad.sp"
    spec = CaseSpec(id="bad", stop="static/reject", sources=(path,), rules=("S-where",))
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], [spec]))
    monkeypatch.setattr(spec_cli, "guide_sources", lambda _: [])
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


def test_spec_check_rejects_invalid_shipped_module(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(spec_cli, "ROOT", tmp_path)
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], []))
    monkeypatch.setattr(spec_cli, "guide_sources", lambda _: [])
    stdlib = tmp_path / "spec/stdlib"
    stdlib.mkdir(parents=True)
    (stdlib / "builtin.sp").write_text("type Bool;\n")
    (stdlib / "os.sp").write_text("type Path {\n")
    (stdlib / "task.sp").write_text("type Task;\n")
    result = runner.invoke(spec_app, ["check"])
    assert result.exit_code == 1, result.output
    assert "stdlib" in result.output
    assert "os.sp" in result.output


def test_spec_check_requires_docs_on_public_members_of_new_stdlib_modules(
    tmp_path, monkeypatch
) -> None:
    monkeypatch.setattr(spec_cli, "ROOT", tmp_path)
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], []))
    monkeypatch.setattr(spec_cli, "guide_sources", lambda _: [])
    stdlib = tmp_path / "spec/stdlib"
    stdlib.mkdir(parents=True)
    for name in ("builtin", "os", "task"):
        (stdlib / f"{name}.sp").write_text(f"## The {name} module.\n", encoding="utf-8")
    extra = stdlib / "extra.sp"
    public_type = "## A record.\npub type T {\n"
    field = "    pub field x: Int;\n}\n"
    extra.write_text(public_type + field, encoding="utf-8")
    result = runner.invoke(spec_app, ["check"])
    assert result.exit_code == 1, result.output
    assert "missing module docstring" in result.output
    assert "pub field x" in result.output
    extra.write_text(
        "## Extra records.\n\n" + public_type + "    ## The value.\n" + field, encoding="utf-8"
    )
    accepted = runner.invoke(spec_app, ["check"])
    assert accepted.exit_code == 0, accepted.output


def test_spec_check_uses_explicit_external_examples(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(spec_cli, "stdlib_files", lambda _: [])
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], []))
    monkeypatch.setattr(spec_cli, "guide_sources", lambda _: [])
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


def test_conform_list_json() -> None:
    result = runner.invoke(conform_app, ["list", "--json"])
    assert result.exit_code == 0
    catalog = json.loads(result.stdout)
    assert catalog["cases"]
    assert catalog["grammar_sha256"]
    first = catalog["cases"][0]
    assert {"id", "stop", "sources", "claims", "source_sha256", "grammar_sha256"} <= set(first)


def test_resources_resolve_outside_the_checkout(tmp_path, monkeypatch) -> None:
    before = runner.invoke(conform_app, ["list", "--json"])
    assert before.exit_code == 0
    monkeypatch.chdir(tmp_path)
    after = runner.invoke(conform_app, ["list", "--json"])
    assert after.exit_code == 0
    assert json.loads(after.stdout) == json.loads(before.stdout)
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

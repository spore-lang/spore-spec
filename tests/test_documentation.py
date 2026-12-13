from __future__ import annotations

import json
from pathlib import Path

import pytest
from typer.testing import CliRunner

from spore_spec import paths
from spore_spec.catalog import digest_files, grammar_digest, load_cases
from spore_spec.cli import spec as spec_cli
from spore_spec.conformance.evidence import record_observation
from spore_spec.documentation import attach_evidence, read_reference, stdlib_files
from spore_spec.models import Binding, CaseSpec, Observation
from spore_spec.reference import render_html, render_text

runner = CliRunner()


def test_public_index_retains_distinct_names_owners_and_source_ranges() -> None:
    ref, problems = read_reference(stdlib_files(paths.ROOT), load_cases())
    assert not problems
    assert all(e.docstring.strip() for e in ref.entries.values())
    assert ref.lookup("builtin.refl").target == "builtin.Id.refl"
    assert ref.lookup("Id.refl") is ref.lookup("builtin.Id.refl")
    assert ref.lookup("funext").origin is None
    assert ref.lookup("funext").definition
    assert ref.lookup("builtin.Id").origin == "primitive"
    assert ref.lookup("builtin.Path").origin == "primitive"
    assert ref.lookup("Path.refl").definition
    assert ref.lookup("Path.inductor").origin == "primitive"
    assert ref.lookup("os.Result.Err.error").kind == "field"
    assert ref.lookup("List.Item.rest").group == ref.lookup("List").group
    assert "os.canonicalize" not in ref.entries
    with pytest.raises(ValueError, match=r"builtin\.Path.*os\.Path"):
        ref.lookup("Path")
    with pytest.raises(ValueError, match="unknown"):
        ref.lookup("os.join_byte")
    for item in ref.entries.values():
        source = (paths.ROOT / item.file).read_bytes()
        assert item.signature in source[item.start : item.end].decode()
        assert item.line == 1 + source[: item.start].count(b"\n")
    assert "List.inductor" in render_text(ref, ref.lookup("List"))
    assert "→ builtin.Id.refl" in render_text(ref, ref.lookup("builtin.refl"))


def test_lookup_and_offline_reference_use_the_same_examples(tmp_path) -> None:
    cli = spec_cli.app
    result = runner.invoke(cli, ["docs", "builtin.Id.inductor", "-f", "json"])
    assert result.exit_code == 0, result.output
    ref = json.loads(result.stdout)
    assert ref["version"] == 1
    assert ref["source_language"] == "en"
    assert list(ref["entries"]) == ["builtin.Id.inductor"]
    examples = ref["examples"]
    example = examples["builtin-mltt-computation#from_id"]
    assert example["type"] == "Int"
    assert example["value"] == "9"
    assert "static from_id" in example["snippet"]
    assert "from_tree" not in example["snippet"]
    assert examples["id-fixed-endpoint-motive"]["stop"] == "static/reject"
    out = tmp_path / "stdlib.html"
    result = runner.invoke(cli, ["docs", "List.inductor", "--format", "html", "-o", str(out)])
    assert result.exit_code == 0, result.output
    page = out.read_text(encoding="utf-8")
    assert '<html lang="en">' in page
    assert 'data-initial="builtin.List.inductor"' in page
    assert 'id="os.Path.join"' in page
    assert 'href="#builtin.Id.refl"' in page
    assert "Expected static rejection" in page and "Expected value  9" in page
    assert "os.canonicalize" not in page
    result = runner.invoke(cli, ["docs", "Id.inductor"])
    assert result.exit_code == 0 and "builtin.Id.inductor" in result.output
    result = runner.invoke(cli, ["docs", "Path"])
    assert result.exit_code == 2
    assert "ambiguous" in result.output


def test_check_and_docs_reject_the_same_invalid_metadata(tmp_path, monkeypatch) -> None:
    source = tmp_path / "extra.sp"
    source.write_text(
        "## Module\n\n## Call it.\n## ```spore\n## static x = ;\n## ```\n"
        '@doc("duplicate") @since("") @doc.example("missing") pub fn f() { 1 }\n'
        "## Broken alias\npub import extra.unknown;\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(spec_cli, "stdlib_files", lambda _: [source])
    monkeypatch.setattr(spec_cli, "guide_sources", lambda _: [])
    monkeypatch.setattr(spec_cli, "iter_shape_items", lambda: ([], []))
    for command in ["docs", "check"]:
        result = runner.invoke(spec_cli.app, [command])
        assert result.exit_code != 0
        for detail in (
            "duplicate @doc",
            "empty @since",
            "invalid spore fence",
            "missing: unknown",
            "unresolved re-export",
        ):
            assert detail in " ".join(result.output.split()), result.output


def test_markdown_is_inert_and_unicode_locations_use_source_bytes(tmp_path: Path) -> None:
    source = tmp_path / "extra.sp"
    source.write_bytes(
        "## 🌱\r\n\r\n## <img> <script>bad()</script> [x](javascript:alert(1))\u2028"
        '@since("1.0") @deprecated("old") pub type T;'.encode()
    )
    ref, problems = read_reference([source], [])
    assert not problems
    item = ref.lookup("extra.T")
    assert item.line == 4
    html = render_html(ref, item)
    assert "<script>bad()" not in html and 'href="javascript:' not in html
    assert "&lt;img&gt;" in html and "Deprecated" in html and "since 1.0" in html


def test_examples_require_real_bindings_and_matching_observations(tmp_path, monkeypatch) -> None:
    module = tmp_path / "extra.sp"
    source = tmp_path / "example.sp"
    module.write_text(
        '## Example\n\n## Read the value.\n@doc.example("numbers#one")\n'
        '@doc.example("numbers#two") pub type T;\n',
        encoding="utf-8",
    )
    case = CaseSpec(
        id="numbers",
        stop="dynamic/ok",
        sources=(source,),
        bindings=(Binding("one", "Int", "1"), Binding("two", "Int", "2")),
    )
    source.write_text("static one = 1; # static two = 2;\n", encoding="utf-8")
    _, problems = read_reference([module], [case])
    assert "numbers#two: expected #binding" in problems[module][0]
    source.write_text("static one = 1; static two = 2;\n", encoding="utf-8")
    ref, problems = read_reference([module], [case])
    assert not problems
    monkeypatch.setattr(paths, "EVIDENCE_DIR", tmp_path / "evidence")
    monkeypatch.setattr(paths, "IMPLEMENTATIONS_DIR", tmp_path)
    (tmp_path / "tester.toml").write_text('name = "tester"\nversion = "1"\n')
    for name, value, sha in (
        ("one", "1", digest_files(case.sources)),
        ("two", "2", "stale"),
    ):
        record_observation(
            Observation(
                case.id,
                "dynamic",
                "ok",
                {"binding": name, "value": value},
                sha,
                grammar_digest(),
                "tester",
                "v1",
            )
        )
    attach_evidence(ref, [case])
    assert ref.examples["numbers#one"].verified_by == ["tester@v1"]
    assert not ref.examples["numbers#two"].verified_by
    record_observation(
        Observation(
            case.id,
            "dynamic",
            "ok",
            {"binding": "two", "value": "3"},
            digest_files(case.sources),
            grammar_digest(),
            "tester",
            "v2",
        )
    )
    with pytest.raises(ValueError, match="conflicting evidence"):
        attach_evidence(ref, [case])


def test_catalog_controls_order_and_inheritance(tmp_path: Path) -> None:
    path = tmp_path / "m.sp"
    path.write_text(
        '@doc.module("M") @doc("A") pub type A { '
        '@doc("X") pub field x: Int; } @doc("B") pub type B; @doc("C") pub type C;',
        encoding="utf8",
    )
    catalog = tmp_path / "docs.toml"
    prefix = 'format = 1\n[groups.measure]\ntitle = "Measure"\nmembers = '
    catalog.write_text(prefix + '["m.B","m.A"]', encoding="utf8")
    ref, errors = read_reference([path], [])
    assert not errors
    assert [e.name for e in ref.members("m")] == ["m.B", "m.A", "m.C"]
    assert ref.lookup("x").group_id == "measure"
    assert ref.lookup("C").group is None
    for members in ['["m.A","m.A"]', '["m.old"]']:
        catalog.write_text(prefix + members, encoding="utf8")
        assert "group member" in read_reference([path], [])[1][path][0]


def test_block_fence_reports_source_location(tmp_path: Path) -> None:
    path = tmp_path / "m.sp"
    source = '@doc.module("""\r\n  🌱\r\n  ```spore\r\n  static x = ;\r\n  ```\r\n  """)'
    path.write_bytes(source.encode())
    _, errors = read_reference([path], [])
    assert f"byte {source.encode().index(b'static')}" in errors[path][0]

"""Exercise review and publication against real syntax, resources and rendering."""

import json
from pathlib import Path

import pytest
from typer.testing import CliRunner

from spore_spec import paths
from spore_spec.catalog import load_cases
from spore_spec.cli import spec
from spore_spec.documentation import read_reference, stdlib_files
from spore_spec.localization import Library, candidates
from spore_spec.reference import render_html, render_text
from spore_spec.syntax import iter_stdlib_items
from spore_spec.translations import materials

runner = CliRunner()


def build(folder: Path, source: str) -> Library:
    path = folder / "m.sp"
    path.write_bytes(('@doc.module("M")\n' + source).encode())
    ref, errors = read_reference([path], [])
    assert not errors
    ref.source_language = "zh-Hans"
    ref.translations = ["en"]
    return Library(ref, folder)


def translate(folder: Path, library: Library, key: str, text: str, extra: str = "") -> Path:
    item = library.materials[key]
    language = library.ref.translations[0]
    path = folder / "locales" / language / "m.toml"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        f'format = 1\nlanguage = "{language}"\nmodule = "m"\n\n[[entry]]\n'
        f'kind = "{item.source["kind"]}"\nname = "{item.source["name"]}"\n'
        f'based_on = "{item.based_on}"\ntext = {json.dumps(text, ensure_ascii=False)}\n{extra}',
        encoding="utf8",
    )
    return path


def test_reader_and_translator_views_of_the_same_contract(tmp_path: Path, monkeypatch) -> None:
    # A complete fixture lets API authors update the real sources without waiting for translations.
    folder = tmp_path / "stdlib"
    folder.mkdir()
    (folder / "docs.toml").write_text(
        'format=1\nsource_language="zh-Hans"\ntranslations=["en"]\n'
        '[groups.identity]\ntitle="同一"\nmembers=["m.refl"]',
        encoding="utf8",
    )
    lib = build(
        folder, '@doc("""\n证明\n\n```spore\nstatic x = 1;\n```\n""") pub fn refl() -> Int;'
    )
    path = translate(folder, lib, "fn:m.refl", "Reflexivity.\n\n{{code.1}}")
    with path.open("a", encoding="utf8") as f:
        f.write(
            '[[entry]]\nkind="module"\nname="m"\ntext="Module"\n'
            f'based_on="{lib.materials["module:m"].based_on}"\n'
        )
    path.with_name("groups.toml").write_text(
        'format=1\nlanguage="en"\nmodule="groups"\n[[entry]]\nkind="group"\n'
        'name="identity"\ntitle="Identity"\n'
        f'based_on="{lib.materials["group:identity"].based_on}"\n',
        encoding="utf8",
    )
    monkeypatch.setattr(spec, "stdlib_files", lambda root: [folder / "m.sp"])

    def docs(*args: str) -> dict:
        result = runner.invoke(spec.app, ["docs", *args])
        assert result.exit_code == 0, result.output
        return json.loads(result.stdout)

    report = docs("-f", "report", "--strict")["en"]
    assert report["complete"]
    assert report["coverage"] == {
        "module": {"current": 1, "total": 1},
        "declaration": {"current": 1, "total": 1},
        "group": {"current": 1, "total": 1},
    }
    key = "m.refl"
    source = docs(key, "-f", "json")
    selected = docs(key, "-f", "json", "-l", "zh-TW", "-l", "EN")
    assert selected["version"] == 2 and source["version"] == 1
    assert source["examples"] == selected["examples"]
    assert list(selected["entries"]) == [key]
    entry = selected["entries"][key]
    assert entry["docstring"] == source["entries"][key]["docstring"]
    assert "Reflexivity." in entry["localized"]["text"]
    assert entry["resolved_language"] == "en"
    assert entry["selection"] == "next_preference"
    assert [s["language"] for s in entry["skipped"]] == ["zh-TW", "zh-Hant-TW", "zh-Hant"]
    assert entry["localized"]["group"] == "Identity"
    baseline = tmp_path / "before.json"
    baseline.write_text(json.dumps(docs("-f", "review")), encoding="utf8")
    current = docs("-f", "review", "--baseline", str(baseline))
    assert current["items"]["fn:" + key]["changes"] == {}
    assert current["items"]["fn:" + key]["based_on"] == entry["based_on"]
    assert "{{code.1}}" in current["items"]["fn:m.refl"]["template"]
    assert docs("-f", "report", "-l", "en-GB")["en-GB"]["parents"] == 2
    assert runner.invoke(spec.app, ["docs", "-l", "en-GB", "--strict"]).exit_code == 2


def test_english_source_and_optional_chinese_translation(tmp_path: Path) -> None:
    (tmp_path / "docs.toml").write_text('format=1\nsource_language="en"\ntranslations=["zh-Hans"]')

    def library(description: str) -> Library:
        path = tmp_path / "m.sp"
        path.write_text(f'@doc.module("Module")\n@doc("{description}") pub type T;')
        ref, errors = read_reference([path], [])
        assert not errors
        return Library(ref, tmp_path)

    original = library("A type.")
    default = original.read([])
    assert default.ui == "en" and default.choices["m.T"].selection == "original"
    assert default.ref.lookup("T").docstring == "A type."
    assert original.read(["zh-Hans"]).choices["m.T"].selection == "fallback"
    translate(tmp_path, original, "type:m.T", "一个类型。")
    current = library("A type.")
    zh = current.read(["zh-CN"])
    assert zh.ui == "zh-Hans" and zh.ref.lookup("T").docstring == "一个类型。"
    assert current.read(["zh-TW"]).choices["m.T"].selection == "fallback"
    assert current.read(["zh-TW", "zh-Hans"]).choices["m.T"].selection == "next_preference"
    assert current.read([], ui="zh-Hans").ref.lookup("T").docstring == "A type."
    assert current.read(["zh-Hans"], ui="en").ui == "en"
    updated = library("Updated type.").read(["zh-Hans"])
    assert updated.choices["m.T"].skipped[0]["reason"] == "outdated"
    assert updated.ref.lookup("T").docstring == "Updated type."


def test_real_aliases_proof_observations_and_expectations() -> None:
    files = stdlib_files(paths.ROOT)
    ref, errors = read_reference(files, load_cases())
    assert not errors
    lib = Library(ref, files[0].parent)
    assert ref.source_language == "en" and "zh-Hans" in ref.translations
    en = lib.read([])
    a, b = [en.ref.lookup(name + ".refl") for name in ("builtin", "cubical")]
    assert a.target != b.target
    assert (
        lib.materials["import:builtin.refl"].based_on
        != lib.materials["import:cubical.refl"].based_on
    )
    assert "cubical.Id.refl" in render_text(en.ref, b, en)
    entry = ref.lookup("builtin.Id.inductor")
    assert lib.export(en, entry)["examples"] == lib.export(None, entry)["examples"]
    example = ref.examples["builtin-mltt-computation#from_id"]
    example.verified_by.append("checker@1")
    original = lib.materials["fn:builtin.Id.inductor"].based_on
    assert materials(ref)["fn:builtin.Id.inductor"].based_on == original
    example.value = "100"
    assert materials(ref)["fn:builtin.Id.inductor"].based_on != original


def test_review_ignores_syntax_layout_and_follows_container_and_target(tmp_path: Path) -> None:
    def version(doc: str, typ: str = "Int", body: str = "1", target: str = "T") -> Library:
        return build(
            tmp_path,
            '@doc("T") pub type T {'
            + f"\n{doc}\npub fn f(x: {typ}) -> Int {{ {body} }}\n}}\n"
            + '@doc("U") pub type U { @doc("D") pub fn f(x: Int) -> Int; }\n'
            + f'@doc("Alias") pub import m.{target}.f;',
        )

    old = version("## D")
    for doc in ('@doc("D")', '    @doc(""""\r\n    D\r\n    """")', '@doc("D") @since("1")'):
        current = version(doc, body="2")
        assert current.materials == old.materials
        assert current.ref.lookup("m.T.f").end != old.ref.lookup("m.T.f").end
    for key in ("fn:m.T.f", "import:m.f"):
        assert version("## D", "Bool").materials[key].based_on != old.materials[key].based_on
    assert version("## D", target="U").materials["import:m.f"] != old.materials["import:m.f"]
    before = build(tmp_path, '@doc("Box") pub type Box[A: Type] { @doc("x") pub field x: A; }')
    after = build(tmp_path, '@doc("Box") pub type Box[A: Type@<1>] { @doc("x") pub field x: A; }')
    assert before.materials["field:m.Box.x"] != after.materials["field:m.Box.x"]


@pytest.mark.parametrize(
    ("a", "b", "key"),
    [
        ("pub static a = 1;", "pub static a = 2;", "static:m.a"),
        ("pub axiom fn f() -> Int;", "pub fn f() -> Int { 1 }", "fn:m.f"),
        (
            'pub type T { @doc("n") pub field n: Int = 1; }',
            'pub type T { @doc("n") pub field n: Int = 2; }',
            "field:m.T.n",
        ),
    ],
)
def test_contract_includes_inference_origin_and_defaults(tmp_path: Path, a, b, key) -> None:
    x, y = (build(tmp_path, '@doc("D") ' + code) for code in (a, b))
    assert x.materials[key] != y.materials[key]


def test_public_namespace_and_split_declaration(tmp_path: Path) -> None:
    code = (
        '@doc("Declare") pub fn f(x: Int) -> Int;\n'
        "pub fn f(x: Int) -> Int { x }\n"
        '@doc("T") pub type T { @doc("Value") pub field n: Int; @doc("Call") pub fn n() -> Int; }\n'
        '@doc("Hidden") pub(pkg) type Hidden { @doc("Leak") pub field nested: Int; }'
    )
    lib = build(tmp_path, code)
    assert lib.ref.lookup("m.f").docstring == "Declare"
    assert lib.ref.lookup("fn:m.T.n").docstring == "Call"
    assert lib.ref.lookup("field:m.T.n").docstring == "Value"
    with pytest.raises(ValueError, match="ambiguous"):
        lib.ref.lookup("m.T.n")
    page = render_html(lib.ref, None)
    assert "Hidden" not in page and "Leak" not in page
    assert 'id="field:m.T.n"' in page and 'id="fn:m.T.n"' in page
    path = tmp_path / "m.sp"
    path.write_text('@doc.module("M")\n' + code.replace("\npub fn", '\n@doc("Body") pub fn'))
    assert "duplicate docstring" in read_reference([path], [])[1][path][0]


def test_change_of_signature_or_visibility_never_publishes_old_prose(tmp_path: Path) -> None:
    source = '@doc("说明") pub fn f(a: Int) -> Int;'
    old = build(tmp_path, source)
    resource = translate(tmp_path, old, "fn:m.f", "Old English")
    original = resource.read_bytes()
    current = build(tmp_path, source)
    assert current.read(["en-US"]).ref.lookup("f").docstring == "Old English"
    new = build(tmp_path, source.replace("a: Int", "a: Bool"))
    assert new.review(old.review())["items"]["fn:m.f"]["changes"].keys() == {"interface"}
    view = new.read(["en"])
    assert view.choices["m.f"].selection == "fallback"
    assert view.choices["m.f"].skipped[0]["reason"] == "outdated"
    item = new.ref.lookup("f")
    assert "Using original" in render_text(view.ref, item, view)
    assert "Old English" not in render_html(view.ref, item, view)
    assert "Old English" not in str(new.export(view, None))
    renamed = build(tmp_path, source.replace("fn f", "fn renamed"))
    assert renamed.catalogs["en"].records["fn:m.f"].status == "orphaned"
    assert renamed.catalogs["en"].records["fn:m.renamed"].status == "missing"
    private = build(tmp_path, source.replace("pub ", ""))
    assert "Old English" not in render_html(private.ref, None)
    assert list(private.ref.entries) == ["m"]
    assert resource.read_bytes() == original
    resource.unlink()
    assert build(tmp_path, source).read(["en"]).ref.lookup("f").docstring == "说明"


@pytest.mark.parametrize(
    "bad",
    [
        "Use `~~` and [ref](#a)",
        "Use `~=` twice `~=` and [ref](#a)",
        "`~=` [ref](https://invalid.example)",
        "`~=` [ref](#a) <script>bad()</script>",
        "`~=` [ref](#a) ![x](image)",
        "`~=` [ref](#a) \x1b[1m",
        "`~=` [ref](#a) \u202e",
        "`~=` [ref](#a) &#x202E;",
        "`~=` [ref](#a)\n\n```spore\nbad\n```",
    ],
)
def test_invalid_protected_content_is_isolated(tmp_path: Path, bad: str) -> None:
    source = '@doc("`~=` [x](#a)") pub type T;'
    lib = build(tmp_path, source)
    translate(tmp_path, lib, "type:m.T", bad)
    updated = Library(lib.ref, tmp_path)
    assert updated.catalogs["en"].records["type:m.T"].status == "invalid"
    assert updated.read(["en"]).ref.lookup("T").docstring == "`~=` [x](#a)"


def test_slots_deprecation_and_permissions(tmp_path: Path) -> None:
    lib = build(
        tmp_path, '@doc("""\nA\n\n```spore\nstatic x = 1;\n```\n""") @deprecated("B") pub type T;'
    )
    key = "type:m.T"
    text = "Text\n\n{{code.1}}"
    for body, extra in [
        (text, ""),
        (text, 'deprecated="B"\nverified_by=["fake"]'),
        ("Text", 'deprecated="B"'),
        (text + "\n{{code.1}}", 'deprecated="B"'),
    ]:
        translate(tmp_path, lib, key, body, extra)
        assert Library(lib.ref, tmp_path).catalogs["en"].records[key].status == "invalid"
    path = translate(tmp_path, lib, key, text, 'deprecated="Old"')
    current = Library(lib.ref, tmp_path).read(["en"])
    assert current.ref.lookup("T").deprecated == "Old"
    assert "static x = 1;" in current.ref.lookup("T").docstring
    path.write_bytes(
        path.read_bytes() + b"\n[[entry]]\n" + path.read_bytes().split(b"[[entry]]\n")[1]
    )
    assert Library(lib.ref, tmp_path).catalogs["en"].records[key].status == "invalid"
    outside = path.rename(tmp_path / "elsewhere")
    path.symlink_to(outside)
    assert Library(lib.ref, tmp_path).catalogs["en"].errors


def test_locale_registration_and_source_only_output(tmp_path: Path) -> None:
    assert candidates("zh-TW") == ["zh-TW", "zh-Hant-TW", "zh-Hant"]
    assert "zh-Hans" not in candidates("zh-Hant-CN")
    assert "sr" not in candidates("sr-Latn")
    assert candidates("zh") == ["zh-Hans"]
    with pytest.raises(ValueError, match="language"):
        candidates("../en")
    lib = build(tmp_path, '@doc("公开") pub type T;')
    path = tmp_path / "m.sp"
    config = tmp_path / "docs.toml"
    config.write_text('format=1\nsource_language="zh-Hans"\ntranslations=["en","EN"]')
    assert "duplicate" in read_reference([path], [])[1][path][0]
    config.write_text('format=1\nsource_language="zh-Hans"\ntranslations=["en"]')
    resource = translate(tmp_path, lib, "type:m.T", "English")
    resource.write_text("not valid TOML")
    assert next(iter_stdlib_items([path], [])).status == "fail"
    assert Library(lib.ref, tmp_path).read([]).ref.lookup("T").docstring == "公开"

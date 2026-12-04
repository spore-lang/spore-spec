from pathlib import Path

import pytest

from spore_spec.ohm import OhmError, parse_batch, parse_file


def test_batch_keeps_order_and_separates_recognition_from_shape(tmp_path: Path) -> None:
    source = tmp_path / "example.sp"
    source.write_bytes('# 🌿\r\nstatic 名 = "a\r\nb";'.encode())
    bad, raw, unknown_op, shape = parse_batch(
        [
            ("static x =", "recognize"),
            (source, "cst"),
            ("static x = a ++ b;", "recognize"),
            (source, "shape"),
        ]
    )
    assert not bad.accepted and bad.stderr
    assert raw.tree == parse_file(source).tree
    assert unknown_op.accepted and unknown_op.tree is None
    assert shape.tree == parse_file(source, shape=True).tree
    with pytest.raises(OhmError, match="undeclared operator"):
        parse_batch([(source, "recognize"), ("static x = a ++ b;", "shape")])


@pytest.mark.parametrize("line_end", ["\n", "\r\n", "\r", "\u2028", "\u2029"])
def test_comments_keep_the_following_declaration(tmp_path: Path, line_end: str) -> None:
    source = tmp_path / "comment.sp"
    source.write_bytes(f"# comment{line_end}static value = 1;{line_end}".encode())
    result = parse_file(source, shape=True)
    assert result.accepted, result.stderr
    declarations = result.tree["c"]
    assert len(declarations) == 1
    assert declarations[0]["n"] == "StaticDecl"


@pytest.mark.parametrize("line_end", ["\n", "\r\n", "\r", "\u2028", "\u2029"])
@pytest.mark.parametrize("escaped", [False, True])
def test_string_line_endings(tmp_path: Path, line_end: str, escaped: bool) -> None:
    source = tmp_path / "string.sp"
    continuation = ("\\" if escaped else "") + line_end
    source.write_bytes(f'static value = "a{continuation}b";'.encode())
    assert parse_file(source).accepted


@pytest.mark.parametrize("escape", ["q", "z", "n", "\\", '"'])
def test_strings_preserve_arbitrary_escapes(tmp_path: Path, escape: str) -> None:
    source = tmp_path / "escape.sp"
    source.write_text(f'static value = "a\\{escape}b";', encoding="utf-8")
    result = parse_file(source)
    assert result.accepted, result.stderr

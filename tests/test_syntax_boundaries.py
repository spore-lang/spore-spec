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


def test_comments_keep_the_following_declaration(tmp_path: Path) -> None:
    line_ends = ["\n", "\r\n", "\r", "\u2028", "\u2029"]
    files = []
    for index, line_end in enumerate(line_ends):
        source = tmp_path / f"comment-{index}.sp"
        source.write_bytes(f"# comment{line_end}static value = 1;{line_end}".encode())
        files.append(source)
    results = parse_batch((path, "shape") for path in files)
    for line_end, result in zip(line_ends, results, strict=True):
        assert result.accepted, f"{line_end!r}: {result.stderr}"
        declarations = result.tree["c"]
        assert len(declarations) == 1
        assert declarations[0]["n"] == "StaticDecl"


def test_string_line_endings(tmp_path: Path) -> None:
    line_ends = ["\n", "\r\n", "\r", "\u2028", "\u2029"]
    files = []
    labels = []
    for index, line_end in enumerate(line_ends):
        for escaped in (False, True):
            source = tmp_path / f"string-{index}-{int(escaped)}.sp"
            continuation = ("\\" if escaped else "") + line_end
            source.write_bytes(f'static value = "a{continuation}b";'.encode())
            files.append(source)
            labels.append((escaped, line_end))
    results = parse_batch((path, "recognize") for path in files)
    for label, result in zip(labels, results, strict=True):
        assert result.accepted, f"{label!r}: {result.stderr}"


def test_strings_preserve_arbitrary_escapes(tmp_path: Path) -> None:
    escapes = ["q", "z", "n", "\\", '"']
    files = []
    for index, escape in enumerate(escapes):
        source = tmp_path / f"escape-{index}.sp"
        source.write_text(f'static value = "a\\{escape}b";', encoding="utf-8")
        files.append(source)
    results = parse_batch((path, "cst") for path in files)
    for escape, result in zip(escapes, results, strict=True):
        assert result.accepted, f"{escape!r}: {result.stderr}"

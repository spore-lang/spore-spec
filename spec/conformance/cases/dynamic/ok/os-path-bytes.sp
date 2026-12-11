import os;

fn path(bytes: List[os.Byte]) -> os.Path { os.Path { bytes: bytes } }
fn joined(base: os.Path, relative: os.Path) -> List[Int] {
    List.inductor[os.Byte](
        xs => List[Int], [], (byte, tail, ints) => List[Int].Item { value: byte.value, rest: ints },
        os.Path.join(base, relative).bytes
    )
}

static root = joined(path([47]), path([97]));
static missing_slash = joined(path([47, 97]), path([98]));
static empty_relative = joined(path([47, 97]), path([]));
static raw = joined(path([47, 255, 47, 47]), path([46, 46, 47, 0]));
static empty_absolute: Bool = path([]).is_absolute();
static slash_absolute: Bool = path([47, 255]).is_absolute();
static byte_relative: Bool = path([255]).is_absolute();

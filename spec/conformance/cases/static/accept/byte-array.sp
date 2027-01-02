import bytes;
import numeric;

static size: ByteArray -> Int = ByteArray.length;
static allocate: Int -> Option[ByteArray] = ByteArray.new;

fn identity(b: ByteArray) -> (b ~= b) { refl(b) }
fn path_carrier(b: ByteArray) -> Path[ByteArray, b, b] { Path.refl(b) }

static base = ByteArray.from_list([1u8, 2u8, 3u8, 4u8]);
static len_ok: ByteArray.length(base) ~= 4 = refl(4);
static set_ok = match ByteArray.set(base, 1, 9u8) {
    Option.Some { value: let b } => ByteArray.to_list(b),
    Option.None {} => List[Byte].Empty {},
};
static set_eq: set_ok ~= [1u8, 9u8, 3u8, 4u8] = refl([1u8, 9u8, 3u8, 4u8]);
static codec_ok = match bytes.write_u16_be(base, 1, 0x1234u16) {
    Option.Some { value: let b } => bytes.read_u16_le(b, 1),
    Option.None {} => Option[numeric.U16].None {},
};
static codec_eq: codec_ok ~= Option[numeric.U16].Some { value: 0x3412u16 } =
    refl(Option[numeric.U16].Some { value: 0x3412u16 });

fn compact_eq(b: ByteArray) -> (ByteArray.compact(b) ~= b) { refl(b) }

static middle = match ByteArray.slice(base, 1, 2) {
    Option.Some { value: let b } => b,
    Option.None {} => ByteArray.from_list([]),
};
static middle_eq: middle ~= ByteArray.from_list([2u8, 3u8]) = refl(middle);
static read_eq: bytes.read_u16_be(middle, 0) ~= Option[numeric.U16].Some { value: 0x0203u16 } =
    refl(Option[numeric.U16].Some { value: 0x0203u16 });
static read_oob: bytes.read_u16_le(middle, 1) ~= Option[numeric.U16].None {} =
    refl(Option[numeric.U16].None {});
static written = match ByteArray.write(base, 2, middle) {
    Option.Some { value: let b } => ByteArray.to_list(b),
    Option.None {} => List[Byte].Empty {},
};
static write_eq: written ~= [1u8, 2u8, 2u8, 3u8] = refl([1u8, 2u8, 2u8, 3u8]);

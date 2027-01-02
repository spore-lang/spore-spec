import bytes;
import numeric;

static U8 = numeric.U8;
static U16 = numeric.U16;
static U32 = numeric.U32;
static U64 = numeric.U64;
static F32 = numeric.F32;
static F64 = numeric.F64;

fn u8_or(o: Option[U8], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U8.to_int(v), Option.None {} => fallback }
}

fn u16_or(o: Option[U16], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U16.to_int(v), Option.None {} => fallback }
}

fn u32_or(o: Option[U32], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U32.to_int(v), Option.None {} => fallback }
}

fn u64_or(o: Option[U64], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U64.to_int(v), Option.None {} => fallback }
}

fn f32_bits_or(o: Option[F32], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U32.to_int(F32.bits(v)), Option.None {} => fallback }
}

fn f64_bits_or(o: Option[F64], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U64.to_int(F64.bits(v)), Option.None {} => fallback }
}

fn all(xs: List[Bool]) -> Bool {
    List.induct[Bool](_ => Bool, true, (ok, _, rest) => if ok { rest } else { false }, xs)
}

fn is_none(o: Option[ByteArray]) -> Bool {
    match o { Option.None {} => true, Option.Some { ... } => false }
}

fn then_write(o: Option[ByteArray], step: ByteArray -> Option[ByteArray]) -> Option[ByteArray] {
    match o {
        Option.Some { value: let b } => step(b),
        Option.None {} => Option[ByteArray].None {},
    }
}

fn typed_ints() -> (: Int, : Int, : Int, : Int, : Int, : Int, : Bool) {
    let built = then_write(
        then_write(
            then_write(
                then_write(
                    then_write(
                        ByteArray.new(16),
                        b => ByteArray.set(b, 0, 0xABu8),
                    ),
                    b => bytes.write_u16_le(b, 1, 0x1234u16),
                ),
                b => bytes.write_u16_be(b, 3, 0x1234u16),
            ),
            b => bytes.write_u32_le(b, 5, 0x01020304u32),
        ),
        b => bytes.write_u32_be(b, 9, 0x01020304u32),
    );
    match built {
        Option.None {} => (-1, -1, -1, -1, -1, -1, false),
        Option.Some { value: let b } => {
            let oob = all([
                is_none(ByteArray.set(b, 16, 1u8)),
                is_none(bytes.write_u16_le(b, 15, 1u16)),
                is_none(bytes.write_u32_be(b, 13, 1u32)),
                is_none(bytes.write_u64_le(b, 9, 1u64)),
                is_none(bytes.write_f32_le(b, 13, 1.0f32)),
                is_none(bytes.write_f64_be(b, 9, 1.0f64)),
                u8_or(ByteArray.get(b, -1), -99) == -99,
                u8_or(ByteArray.get(b, 16), -99) == -99,
                u16_or(bytes.read_u16_le(b, 15), -99) == -99,
                u32_or(bytes.read_u32_be(b, 13), -99) == -99,
                u64_or(bytes.read_u64_le(b, 9), -99) == -99,
                f32_bits_or(bytes.read_f32_le(b, 13), -99) == -99,
                f64_bits_or(bytes.read_f64_be(b, 9), -99) == -99
            ]);
            (
                u8_or(ByteArray.get(b, 0), -1),
                u16_or(bytes.read_u16_le(b, 1), -1),
                u16_or(bytes.read_u16_be(b, 3), -1),
                u16_or(bytes.read_u16_le(b, 2), -1),
                u32_or(bytes.read_u32_le(b, 5), -1),
                u32_or(bytes.read_u32_be(b, 9), -1),
                oob
            )
        },
    }
}

fn typed_64_and_floats() -> (: Int, : Int, : Int, : Int, : Int, : Int, : Int, : Int) {
    match ByteArray.new(16) {
        Option.None {} => (-1, -1, -1, -1, -1, -1, -1, -1),
        Option.Some { value: let c0 } => {
            match (
                bytes.write_u64_le(c0, 1, 0x0102030405060708u64),
                bytes.write_u64_be(c0, 1, 0x0102030405060708u64),
                bytes.write_f32_be(c0, 3, F32.from_bits(2139095041u32)),
                bytes.write_f64_le(c0, 7, -0.0f64),
                bytes.write_f32_le(c0, 0, 0.1f32),
                bytes.write_f64_be(c0, 0, 0.1f64),
            ) {
                (
                    Option.Some { value: let c_le64 },
                    Option.Some { value: let c_be64 },
                    Option.Some { value: let c_snan },
                    Option.Some { value: let c_nz },
                    Option.Some { value: let c_f32 },
                    Option.Some { value: let c_f64 },
                ) => (
                    u64_or(bytes.read_u64_le(c_le64, 1), -1),
                    u64_or(bytes.read_u64_be(c_be64, 1), -1),
                    u8_or(ByteArray.get(c_be64, 1), -1),
                    f32_bits_or(bytes.read_f32_be(c_snan, 3), -1),
                    f64_bits_or(bytes.read_f64_le(c_nz, 7), -1),
                    u8_or(ByteArray.get(c_nz, 14), -1),
                    f32_bits_or(bytes.read_f32_le(c_f32, 0), -1),
                    f64_bits_or(bytes.read_f64_be(c_f64, 0), -1)
                ),
                _ => (-1, -1, -1, -1, -1, -1, -1, -1),
            }
        },
    }
}

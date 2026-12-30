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

fn failed(ok: Bool) -> Bool { if ok { false } else { true } }

fn typed_ints() ~> (: Int, : Int, : Int, : Int, : Int, : Int, : Bool) {
    match ByteBuffer.new(16) {
        Option.None {} => (-1, -1, -1, -1, -1, -1, false),
        Option.Some { value: let b } => {
            let ok = all([
                ByteBuffer.write_u8(b, 0, 0xABu8),
                ByteBuffer.write_u16_le(b, 1, 0x1234u16),
                ByteBuffer.write_u16_be(b, 3, 0x1234u16),
                ByteBuffer.write_u32_le(b, 5, 0x01020304u32),
                ByteBuffer.write_u32_be(b, 9, 0x01020304u32),
                failed(ByteBuffer.write_u8(b, 16, 1u8)),
                failed(ByteBuffer.write_u16_le(b, 15, 1u16)),
                failed(ByteBuffer.write_u32_be(b, 13, 1u32)),
                failed(ByteBuffer.write_u64_le(b, 9, 1u64)),
                failed(ByteBuffer.write_f32_le(b, 13, 1.0f32)),
                failed(ByteBuffer.write_f64_be(b, 9, 1.0f64))
            ]);
            let oob = all([
                u8_or(ByteBuffer.read_u8(b, -1), -99) == -99,
                u8_or(ByteBuffer.read_u8(b, 16), -99) == -99,
                u16_or(ByteBuffer.read_u16_le(b, 15), -99) == -99,
                u32_or(ByteBuffer.read_u32_be(b, 13), -99) == -99,
                u64_or(ByteBuffer.read_u64_le(b, 9), -99) == -99,
                f32_bits_or(ByteBuffer.read_f32_le(b, 13), -99) == -99,
                f64_bits_or(ByteBuffer.read_f64_be(b, 9), -99) == -99
            ]);
            (
                u8_or(ByteBuffer.read_u8(b, 0), -1),
                u16_or(ByteBuffer.read_u16_le(b, 1), -1),
                u16_or(ByteBuffer.read_u16_be(b, 3), -1),
                u16_or(ByteBuffer.read_u16_le(b, 2), -1),
                u32_or(ByteBuffer.read_u32_le(b, 5), -1),
                u32_or(ByteBuffer.read_u32_be(b, 9), -1),
                if ok, oob { true } else { false }
            )
        },
    }
}

fn typed_64_and_floats() ~> (: Int, : Int, : Int, : Int, : Int, : Int, : Int, : Int) {
    match ByteBuffer.new(16) {
        Option.None {} => (-1, -1, -1, -1, -1, -1, -1, -1),
        Option.Some { value: let c } => {
            let _ = ByteBuffer.write_u64_le(c, 1, 0x0102030405060708u64);
            let le64 = u64_or(ByteBuffer.read_u64_le(c, 1), -1);
            let _ = ByteBuffer.write_u64_be(c, 1, 0x0102030405060708u64);
            let be64 = u64_or(ByteBuffer.read_u64_be(c, 1), -1);
            let first_byte = u8_or(ByteBuffer.read_u8(c, 1), -1);
            let _ = ByteBuffer.write_f32_be(c, 3, F32.from_bits(2139095041u32));
            let snan_bits = f32_bits_or(ByteBuffer.read_f32_be(c, 3), -1);
            let _ = ByteBuffer.write_f64_le(c, 7, -0.0f64);
            let neg_zero_bits = f64_bits_or(ByteBuffer.read_f64_le(c, 7), -1);
            let sign_byte = u8_or(ByteBuffer.read_u8(c, 14), -1);
            let _ = ByteBuffer.write_f32_le(c, 0, 0.1f32);
            let f32_le_bits = f32_bits_or(ByteBuffer.read_f32_le(c, 0), -1);
            let _ = ByteBuffer.write_f64_be(c, 0, 0.1f64);
            let f64_be_bits = f64_bits_or(ByteBuffer.read_f64_be(c, 0), -1);
            (le64, be64, first_byte, snan_bits, neg_zero_bits, sign_byte, f32_le_bits, f64_be_bits)
        },
    }
}

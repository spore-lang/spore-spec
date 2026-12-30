import numeric;

static U8 = numeric.U8;
static U16 = numeric.U16;
static U32 = numeric.U32;
static U64 = numeric.U64;
static I8 = numeric.I8;
static I16 = numeric.I16;
static I32 = numeric.I32;
static I64 = numeric.I64;

fn opt_u8(o: Option[U8], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U8.to_int(v), Option.None {} => fallback }
}

fn opt_u16(o: Option[U16], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U16.to_int(v), Option.None {} => fallback }
}

fn opt_u32(o: Option[U32], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U32.to_int(v), Option.None {} => fallback }
}

fn opt_u64(o: Option[U64], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => U64.to_int(v), Option.None {} => fallback }
}

fn opt_i8(o: Option[I8], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => I8.to_int(v), Option.None {} => fallback }
}

fn opt_i32(o: Option[I32], fallback: Int) -> Int {
    match o { Option.Some { value: let v } => I32.to_int(v), Option.None {} => fallback }
}

fn pack_bytes(xs: List[U8]) -> Int {
    List.induct[U8](_ => Int, 0, (b, _, acc) => U8.to_int(b) + 256 * acc, xs)
}

static bounds = (
    U8.to_int(U8.min),
    U8.to_int(U8.max),
    I8.to_int(I8.min),
    I8.to_int(I8.max),
    U64.to_int(U64.max),
    I64.to_int(I64.min)
);

static unsigned_modes = (
    U8.to_int(U8.add_sat(250u8, 10u8)),
    U8.to_int(U8.add_wrap(250u8, 10u8)),
    opt_u8(U8.add_checked(250u8, 10u8), -1),
    U8.to_int(U8.subtract_sat(3u8, 10u8)),
    U8.to_int(U8.subtract_wrap(3u8, 10u8)),
    opt_u8(U8.subtract_checked(3u8, 10u8), -1),
    U16.to_int(U16.multiply_sat(300u16, 300u16)),
    U16.to_int(U16.multiply_wrap(300u16, 300u16)),
    opt_u16(U16.multiply_checked(200u16, 300u16), -1),
    U8.to_int(U8.divide(20u8, 3u8)),
    U8.to_int(U8.remainder(20u8, 3u8)),
    opt_u8(U8.divide_checked(20u8, 0u8), -1),
    opt_u8(U8.remainder_checked(20u8, 0u8), -1)
);

static signed_modes = (
    I8.to_int(I8.negate_sat(I8.min)),
    I8.to_int(I8.negate_wrap(I8.min)),
    opt_i8(I8.negate_checked(I8.min), 999),
    I8.to_int(I8.divide_sat(I8.min, -1i8)),
    I8.to_int(I8.divide_wrap(I8.min, -1i8)),
    opt_i8(I8.divide_checked(I8.min, -1i8), 999),
    opt_i8(I8.divide_checked(10i8, 0i8), 888),
    I8.to_int(I8.remainder(I8.min, -1i8)),
    I32.to_int(I32.divide_sat(-7i32, 3i32)),
    I32.to_int(I32.remainder(-7i32, 3i32)),
    I32.to_int(I32.divide_sat(7i32, -3i32)),
    I32.to_int(I32.remainder(7i32, -3i32))
);

static bridges = (
    U8.to_int(U8.from_int_sat(-5)),
    U8.to_int(U8.from_int_wrap(-5)),
    opt_u8(U8.try_from_int(256), -1),
    I16.to_int(I16.from_int_sat(40000)),
    I16.to_int(I16.from_u8(255u8)),
    I64.to_int(I64.from_i32(-2147483648i32)),
    U64.to_int(U64.from_u32(4294967295u32)),
    U8.to_int(I8.to_unsigned_bits(-1i8)),
    I8.to_int(U8.to_signed_bits(255u8)),
    U32.to_int(U32.from_signed_bits(-1i32)),
    opt_i32(I32.try_from_int(-2147483648), 0)
);

static bitwise = (
    U8.to_int(U8.bit_and(0xF0u8, 0x3Cu8)),
    U8.to_int(U8.bit_or(0xF0u8, 0x0Fu8)),
    U8.to_int(U8.bit_xor(0xAAu8, 0xFFu8)),
    U8.to_int(U8.bit_not(0u8)),
    U8.to_int(U8.shl(1u8, 8u8)),
    U8.to_int(U8.shr(0x80u8, 7u8)),
    U8.to_int(U8.shr(0xFFu8, 8u8)),
    I8.to_int(I8.shr(-8i8, 1u8)),
    I8.to_int(I8.shr(-1i8, 8u8)),
    I8.to_int(I8.shr(7i8, 8u8)),
    U8.to_int(U8.rotate_left(0x81u8, 1u8)),
    U8.to_int(U8.rotate_right(0x81u8, 9u8)),
    U8.to_int(U8.count_ones(0x55u8)),
    U8.to_int(U32.leading_zeros(0u32)),
    U8.to_int(U64.trailing_zeros(0u64)),
    U8.to_int(U16.leading_zeros(0x00FFu16))
);

static endian = (
    pack_bytes(U16.to_le_bytes(0x1234u16)),
    pack_bytes(U16.to_be_bytes(0x1234u16)),
    opt_u32(U32.from_le_bytes([4u8, 3u8, 2u8, 1u8]), -1),
    opt_u32(U32.from_be_bytes([1u8, 2u8, 3u8]), -1),
    opt_u64(U64.from_be_bytes(U64.to_be_bytes(0x0102030405060708u64)), -1)
);

static ordering = (
    U8.same(10u8, 10u8),
    U8.lt(10u8, 20u8),
    I8.lt(-10i8, 1i8),
    I8.ge(-1i8, -2i8),
    I64.gt(1i64, -1i64)
);

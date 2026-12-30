import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
fn b32(x: F32) -> Int { numeric.U32.to_int(F32.bits(x)) }
fn b64(x: F64) -> Int { numeric.U64.to_int(F64.bits(x)) }

static zero = F32.from_int(0);
static minus_zero = F32.negate(zero);
static one = F32.from_int(1);
static infinity = F32.divide(one, zero);
static signed = (b32(F32.add(minus_zero, minus_zero)), b32(F32.subtract(one, one)));
static quotient = (b32(F32.divide(one, minus_zero)), b32(F32.divide(minus_zero, infinity)));
static invalid = (
    b32(F32.divide(zero, zero)),
    b32(F32.divide(infinity, infinity)),
    b32(F32.subtract(infinity, infinity)),
    b32(F32.multiply(zero, infinity))
);
static roots = (b32(F32.sqrt(F32.from_int(2))), b32(F32.sqrt(minus_zero)));

static two = F64.from_int(2);
static three = F64.from_int(3);
static ratio = F64.divide(two, three);
static ordinary = (
    b64(F64.add(two, three)),
    b64(F64.subtract(two, three)),
    b64(F64.multiply(two, three)),
    b64(ratio)
);
static square_roots = (b64(F64.sqrt(two)), b64(F64.sqrt(F64.negate(two))));
static normalized = b64(F64.add(F64.from_bits(numeric.U64.from_int_wrap(-1)), two));

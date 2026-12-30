import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
static U32 = numeric.U32;
static U64 = numeric.U64;
fn b32(x: F32) -> Int { U32.to_int(F32.bits(x)) }
fn b64(x: F64) -> Int { U64.to_int(F64.bits(x)) }

# Preserve signaling payloads through transport and sign changes.
static nan32 = F32.from_bits(2139095041u32);
static nan64 = F64.from_bits(9218868437227405313u64);
static encoding32 = (b32(nan32), b32(F32.negate(nan32)));
static encoding64 = (b64(nan64), b64(F64.negate(nan64)));
static low32 = (b32(F32.from_bits(U32.from_int_wrap(-1))), b32(F32.from_bits(U32.from_int_wrap(4294967297))));
static low64 = (b64(F64.from_bits(U64.from_int_wrap(-1))), b64(F64.from_bits(U64.from_int_wrap(18446744073709551617))));

static zero = F32.from_int(0);
static minus_zero = F32.negate(zero);
static zeros = (F32.same(zero, minus_zero), F32.lt(minus_zero, zero), F32.le(zero, minus_zero));
static less = (F32.lt(F32.from_int(-2), zero), F32.le(F32.from_int(1), zero));
static unordered = (F64.same(nan64, nan64), F64.lt(nan64, F64.from_int(0)), F64.le(nan64, nan64));
static finite32 = (F32.is_finite(F32.from_bits(1u32)), F32.is_finite(nan32));
static finite64 = (F64.is_finite(F64.from_int(-1)), F64.is_finite(F64.from_bits(9218868437227405312u64)));
static widened = b64(F64.from_f32(F32.from_bits(1u32)));
static widened_nan = b64(F64.from_f32(nan32));

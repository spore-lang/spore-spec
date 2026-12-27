# Preserve signaling payloads through transport and sign changes.
static nan32 = F32.from_bits(2139095041);
static nan64 = F64.from_bits(9218868437227405313);
static encoding32 = (F32.bits(nan32), F32.bits(F32.negate(nan32)));
static encoding64 = (F64.bits(nan64), F64.bits(F64.negate(nan64)));
static low32 = (F32.bits(F32.from_bits(-1)), F32.bits(F32.from_bits(4294967297)));
static low64 = (F64.bits(F64.from_bits(-1)), F64.bits(F64.from_bits(18446744073709551617)));

static zero = F32.from_int(0);
static minus_zero = F32.negate(zero);
static zeros = (F32.same(zero, minus_zero), F32.lt(minus_zero, zero), F32.le(zero, minus_zero));
static less = (F32.lt(F32.from_int(-2), zero), F32.le(F32.from_int(1), zero));
static unordered = (F64.same(nan64, nan64), F64.lt(nan64, F64.from_int(0)), F64.le(nan64, nan64));
static finite32 = (F32.is_finite(F32.from_bits(1)), F32.is_finite(nan32));
static finite64 = (F64.is_finite(F64.from_int(-1)), F64.is_finite(F64.from_bits(9218868437227405312)));
static widened = F64.bits(F64.from_f32(F32.from_bits(1)));
static widened_nan = F64.bits(F64.from_f32(nan32));

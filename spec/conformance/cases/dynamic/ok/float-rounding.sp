import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
fn b32(x: F32) -> Int { numeric.U32.to_int(F32.bits(x)) }
fn b64(x: F64) -> Int { numeric.U64.to_int(F64.bits(x)) }

# Integers halfway between consecutive representable values.
static ties32 = (b32(F32.from_int(16777217)), b32(F32.from_int(16777219)));
static ties64 = (b64(F64.from_int(9007199254740993)), b64(F64.from_int(9007199254740995)));

# 2^54 + 2^30 + 1 lies just above a binary32 midpoint. Going through F64 loses the final bit.
static n = 18014399583223809;
static direct = b32(F32.from_int(n));
static twice = b32(F32.from_f64(F64.from_int(n)));

# Half an ulp beyond the largest finite binary32 value, and one integer before it.
static boundary = 340282356779733661637539395458142568448;
static overflow32 = (b32(F32.from_int(boundary - 1)), b32(F32.from_int(boundary)));
static huge = 340282366920938463463374607431768211456;
static fourth = (huge * huge) * (huge * huge);
static overflow64 = b64(F64.from_int(-(fourth * fourth)));

# At the bottom of the subnormal range, half steps still round to even.
static half = F32.divide(F32.from_bits(1u32), F32.from_int(2));
static more = F32.divide(F32.from_bits(3u32), F32.from_int(2));
static tiny = F64.divide(F64.negate(F64.from_bits(1u64)), F64.from_int(2));
static subnormal = (b32(half), b32(more), b64(tiny));

# (1 + 2^-23)(1 - 2^-23) rounds to 1 before subtraction.
static product = F32.multiply(F32.from_bits(1065353217u32), F32.from_bits(1065353214u32));
static separate = b32(F32.subtract(product, F32.from_int(1)));

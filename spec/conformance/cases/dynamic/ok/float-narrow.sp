import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
fn b32(x: F32) -> Int { numeric.U32.to_int(F32.bits(x)) }

fn narrow(x: F64) -> (: Int, : Int, : Int) {
    (b32(F32.from_f64_down(x)), b32(F32.from_f64(x)), b32(F32.from_f64_up(x)))
}

# Exact, then the first two binary32 midpoints above 1.
static exact = narrow(F64.from_int(1));
static halfway_even = narrow(F64.from_bits(4607182419068452864u64));
static halfway_odd = narrow(F64.from_bits(4607182419605323776u64));
static negative_zero = narrow(F64.negate(F64.from_int(0)));
static near_zero = narrow(F64.from_bits(1u64));
static below_zero = narrow(F64.negate(F64.from_bits(1u64)));
static maximum = F64.from_bits(9218868437227405311u64);
static overflow = narrow(maximum);
static negative_overflow = narrow(F64.negate(maximum));
static infinity = narrow(F64.from_bits(9218868437227405312u64));
static unordered = narrow(F64.from_bits(numeric.U64.from_int_wrap(-1)));

fn narrow(x: F64) -> (: Int, : Int, : Int) {
    (F32.bits(F32.from_f64_down(x)), F32.bits(F32.from_f64(x)), F32.bits(F32.from_f64_up(x)))
}

# Exact, then the first two binary32 midpoints above 1.
static exact = narrow(F64.from_int(1));
static halfway_even = narrow(F64.from_bits(4607182419068452864));
static halfway_odd = narrow(F64.from_bits(4607182419605323776));
static negative_zero = narrow(F64.negate(F64.from_int(0)));
static near_zero = narrow(F64.from_bits(1));
static below_zero = narrow(F64.negate(F64.from_bits(1)));
static maximum = F64.from_bits(9218868437227405311);
static overflow = narrow(maximum);
static negative_overflow = narrow(F64.negate(maximum));
static infinity = narrow(F64.from_bits(9218868437227405312));
static unordered = narrow(F64.from_bits(-1));

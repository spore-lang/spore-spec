static zero = F32.from_int(0);
static minus_zero = F32.negate(zero);
static one = F32.from_int(1);
static infinity = F32.divide(one, zero);
static signed = (F32.bits(F32.add(minus_zero, minus_zero)), F32.bits(F32.subtract(one, one)));
static quotient = (F32.bits(F32.divide(one, minus_zero)), F32.bits(F32.divide(minus_zero, infinity)));
static invalid = (
    F32.bits(F32.divide(zero, zero)),
    F32.bits(F32.divide(infinity, infinity)),
    F32.bits(F32.subtract(infinity, infinity)),
    F32.bits(F32.multiply(zero, infinity))
);
static roots = (F32.bits(F32.sqrt(F32.from_int(2))), F32.bits(F32.sqrt(minus_zero)));

static two = F64.from_int(2);
static three = F64.from_int(3);
static ratio = F64.divide(two, three);
static ordinary = (
    F64.bits(F64.add(two, three)),
    F64.bits(F64.subtract(two, three)),
    F64.bits(F64.multiply(two, three)),
    F64.bits(ratio)
);
static square_roots = (F64.bits(F64.sqrt(two)), F64.bits(F64.sqrt(F64.negate(two))));
static normalized = F64.bits(F64.add(F64.from_bits(-1), two));

fn adjacent32(x: F32) -> (: Int, : Int) {
    (F32.bits(F32.next_down(x)), F32.bits(F32.next_up(x)))
}
fn adjacent64(x: F64) -> (: Int, : Int) {
    (F64.bits(F64.next_down(x)), F64.bits(F64.next_up(x)))
}

static positive_zero = adjacent32(F32.from_int(0));
static negative_zero = adjacent32(F32.negate(F32.from_int(0)));
static to_zero = (
    F64.bits(F64.next_down(F64.from_bits(1))),
    F64.bits(F64.next_up(F64.negate(F64.from_bits(1))))
);
static maximum = adjacent32(F32.from_bits(2139095039));
static positive_infinity = adjacent64(F64.from_bits(9218868437227405312));
static negative_infinity = adjacent64(F64.negate(F64.from_bits(9218868437227405312)));
static unordered = adjacent32(F32.from_bits(-1));

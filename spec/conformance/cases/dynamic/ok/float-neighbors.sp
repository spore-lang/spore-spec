import numeric;

static F32 = numeric.F32;
static F64 = numeric.F64;
fn b32(x: F32) -> Int { numeric.U32.to_int(F32.bits(x)) }
fn b64(x: F64) -> Int { numeric.U64.to_int(F64.bits(x)) }

fn adjacent32(x: F32) -> (: Int, : Int) {
    (b32(F32.next_down(x)), b32(F32.next_up(x)))
}
fn adjacent64(x: F64) -> (: Int, : Int) {
    (b64(F64.next_down(x)), b64(F64.next_up(x)))
}

static positive_zero = adjacent32(F32.from_int(0));
static negative_zero = adjacent32(F32.negate(F32.from_int(0)));
static to_zero = (
    b64(F64.next_down(F64.from_bits(1u64))),
    b64(F64.next_up(F64.negate(F64.from_bits(1u64))))
);
static maximum = adjacent32(F32.from_bits(2139095039u32));
static positive_infinity = adjacent64(F64.from_bits(9218868437227405312u64));
static negative_infinity = adjacent64(F64.negate(F64.from_bits(9218868437227405312u64)));
static unordered = adjacent32(F32.from_bits(numeric.U32.from_int_wrap(-1)));

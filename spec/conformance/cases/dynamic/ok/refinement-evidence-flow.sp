fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Int when byte_range(self);
static NonNegative = Int when self >= 0;
fn pack(x: Int, lower: holds(x >= 0), upper: holds(x < 256)) -> Byte { x }
fn widen(b: Byte) -> NonNegative { b }
fn narrow(x: Int) -> Byte {
    if x >= 0, x < 256 { x } else { 0 }
}
fn from_parts(x: Int) -> Int {
    if lo: x >= 0 {
        if hi: x < 256 { widen(pack(x, lo, hi)) } else { 0 }
    } else { 0 }
}
fn use_nonzero(x: Int, h: holds(0 = x) -> Empty) -> Int { x }
fn except_zero(x: Int) -> Int {
    match x {
        0 => 42,
        1 => use_nonzero(x, _),
        _ => use_nonzero(x, _)
    }
}
static lower_bound: Int = narrow(0);
static upper_bound: Int = from_parts(255);
static outside: Int = narrow(256);
static second_arm = except_zero(1);
static fallback = except_zero(7);

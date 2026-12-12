fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Refined[Int, x => if byte_range(x) { Unit } else { Empty }];
fn as_byte(x: Int) -> Byte {
    if byte_range(x) { x } else { 0 }
}
fn holds(lo: Int, hi: Int) -> Type@<0> { when (lo <= hi) }
fn require_ordered(
    lo: Int,
    hi: Int,
    ok: holds(lo, hi)
) -> Int {
    hi - lo
}
fn span(lo: Int, hi: Int) -> Int {
    if h: lo <= hi {
        require_ordered(lo, hi, h)
    } else {
        0
    }
}

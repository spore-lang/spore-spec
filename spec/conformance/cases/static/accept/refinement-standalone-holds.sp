fn byte_range(x: Int) -> Bool { if x >= 0, x < 256 { true } else { false } }
static Byte = Refined[Int, x => if byte_range(x) { Unit } else { Empty }];
fn as_byte(x: Int) -> Byte {
    if byte_range(x) { x } else { 0 }
}
fn require_ordered(
    lo: Int,
    hi: Int,
    ok: if lo <= hi { Unit } else { Empty }
) -> Int {
    hi - lo
}
fn span(lo: Int, hi: Int) -> Int {
    if lo <= hi {
        let checked = lo;
        let pair: Refined[Int, x => if x <= hi { Unit } else { Empty }] = checked;
        require_ordered(pair.value, hi, pair.valid)
    } else {
        0
    }
}

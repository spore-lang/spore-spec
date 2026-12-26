fn eq(x: Int, y: Int) -> Bool { Int.same(x, y) }
fn by_test(d: Int, h: when (eq(d, 7))) -> when (7 = d) { _ }
fn expanded(x: Int, y: Int) -> Bool { if Int.le(x, y) { Int.le(y, x) } else { false } }
fn by_body(d: Int, h: when (expanded(d, 7))) -> when (7 = d) { _ }
fn quotient(d: Int) -> Int {
    let ok = Int.is_nonzero(d);
    if ok {
        let same: ok ~= Int.is_nonzero(d) = refl(ok);
        12 / d
    } else { 0 }
}
fn remainder(d: Int) -> Int {
    let k = 0;
    let zero = eq(d, k);
    if zero { 0 } else { 12 % d }
}
fn grouped(d: Int, b: Bool) -> Int {
    let ok = d != 0;
    let p = (b, ok);
    if p { 1 / d } else { 0 }
}

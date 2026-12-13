axiom static fake: when (Int.is_nonzero(0));
fn quotient(x: Int, d: Int, erased h: when (Int.is_nonzero(d))) -> Int { x / d }
static bad = quotient(1, 0, fake);

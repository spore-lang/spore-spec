static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn inc(x: Octet, y: Octet, h: when (y.value < 255)) -> Octet {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(y.value, 255, h);
    x.value + 1
}

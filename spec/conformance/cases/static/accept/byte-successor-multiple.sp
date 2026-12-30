static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn inc(x: Octet, h: when (x.value < 255), k: when (x.value < 255)) -> Octet {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, _);
    x.value + 1
}

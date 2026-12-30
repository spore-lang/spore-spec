static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn inc(x: Octet) -> Octet {
    let lo = Int.succ_nonneg(x.value, _);
    x.value + 1
}

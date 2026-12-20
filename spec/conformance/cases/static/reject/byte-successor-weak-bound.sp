fn inc(x: Byte, h: when (x.value <= 255)) -> Byte {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, h);
    x.value + 1
}

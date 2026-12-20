fn inc(x: Byte) -> Byte {
    let lo = Int.succ_nonneg(x.value, _);
    x.value + 1
}

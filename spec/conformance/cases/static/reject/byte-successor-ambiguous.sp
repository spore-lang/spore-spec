import os;
fn inc(x: os.Byte, h: when (x.value < 255), k: when (x.value < 255)) -> os.Byte {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(x.value, 255, _);
    x.value + 1
}

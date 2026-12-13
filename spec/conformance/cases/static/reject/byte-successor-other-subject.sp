import os;
fn inc(x: os.Byte, y: os.Byte, h: when (y.value < 255)) -> os.Byte {
    let lo = Int.succ_nonneg(x.value, _);
    let hi = Int.succ_lt_succ(y.value, 255, h);
    x.value + 1
}

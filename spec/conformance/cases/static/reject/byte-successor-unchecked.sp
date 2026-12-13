import os;
fn inc(x: os.Byte) -> os.Byte {
    let lo = Int.succ_nonneg(x.value, _);
    x.value + 1
}

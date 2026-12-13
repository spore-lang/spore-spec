import os;

effect Read { fn byte() -> os.Byte; }
fn unsafe() -[Read]-> os.Byte {
    let x = perform Read.byte();
    if h: x.value < 255 {
        let y = perform Read.byte();
        let lo = Int.succ_nonneg(y.value, _);
        let hi = Int.succ_lt_succ(x.value, 255, h);
        y.value + 1
    } else { x }
}

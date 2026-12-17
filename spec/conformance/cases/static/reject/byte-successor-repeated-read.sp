import os;

fn unsafe(cell: Ref[os.Byte]) ~> os.Byte {
    let x = Ref.get(cell);
    if h: x.value < 255 {
        let y = Ref.get(cell);
        let lo = Int.succ_nonneg(y.value, _);
        let hi = Int.succ_lt_succ(x.value, 255, h);
        y.value + 1
    } else { x }
}

static Octet = Int when (Int.le(0, self), Int.lt(self, 256));

fn unsafe(cell: Ref[Octet]) ~> Octet {
    let x = Ref.get(cell);
    if h: x.value < 255 {
        let y = Ref.get(cell);
        let lo = Int.succ_nonneg(y.value, _);
        let hi = Int.succ_lt_succ(x.value, 255, h);
        y.value + 1
    } else { x }
}

static Positive = Int when self > 0;
fn via(p: Positive, erased h: when (p.value > 0)) -> Positive {
    let n: Int = p;
    n
}
fn bad(p: Positive, erased h: when (p.value > 0)) -> (via(p, h) ~= p) { refl(p) }

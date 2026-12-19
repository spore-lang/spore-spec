static Positive = Int when self > 0;
fn keep(p: Positive, erased h: when (p.value > 0)) -> Positive { p }
fn via(p: Positive, erased h: when (p.value > 0)) -> Positive {
    let n: Int = p;
    n
}
fn preserved(p: Positive, erased h: when (p.value > 0)) -> (keep(p, h) ~= p) { refl(p) }
fn selected(p: Positive, erased h: when (p.value > 0)) ->
    (via(p, h) ~= Positive { value: p.value, valid: h }) { refl(via(p, h)) }

fn bad(f: Int -> Int, p: f ~~ f, q: f ~~ f) -> (
    Path.funext[Int, _ => Int, f, f](Path.pointwise(p)) ~= q
) { refl(q) }

static exact: ((-7 / 3) ~= (-3)) = refl(-3);
static remainder: ((-7 % (-3)) ~= 2) = refl(2);
fn keep(x: Int, d: Int.NonZero) -> (x / d ~= x / d) { refl(x / d) }
fn with_evidence(x: Int, d: Int, h: when (Int.is_nonzero(d))) -> Int { Int.remainder(x, d) }

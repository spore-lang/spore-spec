fn expand(f: Int -> Int) -> (((x: Int) => f(x)) ~= f) { refl(f) }

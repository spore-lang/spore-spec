fn expand[p: Purity](f: Int -[p]-> Int) -> (((x: Int) => f(x)) ~= f) { refl(f) }

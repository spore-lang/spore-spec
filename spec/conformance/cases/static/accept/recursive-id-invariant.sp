fn keep(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { rest: let tail, ... } => keep(tail, seed),
    }
}

fn invariant(xs: List[Int], seed: Int) -> (keep(xs, seed) ~= seed) {
    match xs {
        List[Int].Empty {} => refl(seed),
        List[Int].Item { rest: let tail, ... } => invariant(tail, seed),
    }
}

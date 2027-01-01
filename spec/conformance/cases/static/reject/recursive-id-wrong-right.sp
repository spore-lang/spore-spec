fn keep(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { rest: let tail, ... } => keep(tail, seed),
    }
}

fn choose(xs: List[Int], seed: Int, spare: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { ... } => spare,
    }
}

fn invariant(xs: List[Int], seed: Int, spare: Int) -> (keep(xs, seed) ~= choose(xs, seed, spare)) {
    match xs {
        List[Int].Empty {} => refl(seed),
        List[Int].Item { rest: let tail, ... } => invariant(tail, seed, 0),
    }
}

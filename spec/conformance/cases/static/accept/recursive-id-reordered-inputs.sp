fn identify(x: Int) -> Int { x }

fn keep(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => identify(seed),
        List[Int].Item { rest: let tail, ... } => keep(tail, seed),
    }
}

fn hold(seed: Int, xs: List[Int]) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { rest: let tail, ... } => hold(seed, tail),
    }
}

fn invariant(xs: List[Int], seed: Int) -> (keep(xs, seed) ~= hold(seed, xs)) {
    match xs {
        List[Int].Empty {} => refl(seed),
        List[Int].Item { rest: let tail, ... } => invariant(tail, seed),
    }
}

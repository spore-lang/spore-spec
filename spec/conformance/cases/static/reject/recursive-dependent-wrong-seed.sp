fn latest(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(tail, x),
    }
}

fn@<u, v, w> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, x: B(i)) -> Type@<v>,
    C: (i: Int, x: B(i), y: D(i, x)) -> Type@<w>,
](
    xs: List[Int], seed: Int,
    p: B(latest(xs, seed)),
    q: D(latest(xs, seed), p),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
) -> C(latest(xs, seed), p, q) {
    match xs {
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } => deliver[B, D, C](tail, seed, p, q, k),
    }
}

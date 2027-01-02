fn latest(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(tail, x),
    }
}

fn@<u, v, w> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, x: B(i)) -> Type@<v>,
    C: Int -> Type@<w>,
](
    xs: List[Int], seed: Int,
    p: B(latest(xs, seed)),
    q: D(latest(xs, seed), p),
    change: (i: Int, x: B(i)) -> B(i),
    move: (i: Int, x: B(i), y: D(i, x)) -> D(i, change(i, x)),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i),
) -> C(latest(xs, seed)) {
    match xs {
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } =>
            deliver[B, D, C](
                tail, x,
                change(latest(tail, x), p), move(latest(tail, x), p, q),
                (i, a) => change(i, change(i, a)),
                (i, a, b) => move(i, change(i, a), move(i, a, b)),
                (i, a, b) => k(i, change(i, a), move(i, a, b)),
            ),
    }
}

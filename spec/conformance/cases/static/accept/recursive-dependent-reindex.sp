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
    change: (i: Int, x: B(i)) -> B(i),
    move: (i: Int, x: B(i), y: D(i, x)) -> D(i, change(i, x)),
    read: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, change(i, x), move(i, x, y)),
) -> C(latest(xs, seed), change(latest(xs, seed), p), move(latest(xs, seed), p, q)) {
    match xs {
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } =>
            deliver[
                i => B(i),
                (i, a) => D(i, change(i, a)),
                (i, a, b) => C(i, change(i, a), b),
            ](
                tail, x,
                p, move(latest(tail, x), p, q),
                (i, a) => a, (i, a, b) => b,
                (i, a, b) => read(i, change(i, a), b),
                (i, a, b) => read(i, change(i, a), b),
            ),
    }
}

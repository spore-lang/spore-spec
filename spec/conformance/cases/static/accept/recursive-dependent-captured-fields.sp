fn@<u, v, w> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, x: B(i)) -> Type@<v>,
    C: (i: Int, x: B(i), y: D(i, x)) -> Type@<w>,
](
    xs: List[Int], seed: Int,
    p: B(seed),
    q: D(seed, p),
    change: (i: Int, x: B(i)) -> B(i),
    move: (i: Int, x: B(i), y: D(i, x)) -> D(i, change(i, x)),
    read: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, change(i, x), move(i, x, y)),
) -> C(seed, change(seed, p), move(seed, p, q)) {
    match xs {
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: 1, rest: let tail } =>
            deliver[B, D, C](
                tail, seed, change(seed, p), move(seed, p, q),
                (i, a) => a, (i, a, b) => b, read, read,
            ),
        List[Int].Item { value: let x, rest: let tail } =>
            deliver[i => B(seed), (i, a) => D(seed, a), (i, a, b) => C(seed, a, b)](
                tail, x,
                change(seed, p), move(seed, p, q),
                (i, a) => change(seed, p), (i, a, b) => move(seed, p, q),
                (i, a, b) => read(seed, a, b),
                (i, a, b) => read(seed, change(seed, p), move(seed, p, q)),
            ),
    }
}

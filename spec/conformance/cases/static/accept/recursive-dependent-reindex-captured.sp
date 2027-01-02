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
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
) -> C(seed, p, q) {
    match xs {
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } =>
            deliver[i => B(seed), (i, a) => D(seed, change(seed, p)), (i, a, b) => C(seed, p, q)](
                tail, x,
                change(seed, p), move(seed, p, q),
                (i, a) => a, (i, a, b) => b,
                (i, a, b) => k(seed, p, q), (i, a, b) => k(seed, p, q),
            ),
    }
}

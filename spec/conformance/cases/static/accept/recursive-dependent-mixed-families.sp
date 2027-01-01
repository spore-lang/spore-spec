fn@<u, v, w> step[
    B: Int -> Type@<u>,
    D: (i: Int, a: B(i)) -> Type@<v>,
    C: Int -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n), q: D(n, p),
    change: (i: Int, a: B(i)) -> B(i),
    move: (i: Int, a: B(i), b: D(i, a)) -> D(i, change(i, a)),
    k: (i: Int, a: B(i), b: D(i, a)) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n, p, q),
        List[Int].Item { rest: let tail, ... } =>
            step[B, (i, a) => D(i, change(i, a)), C](
                tail, n, p, move(n, p, q), change,
                (i, a, b) => move(i, change(i, a), b),
                (i, a, b) => k(i, change(i, a), b),
            ),
    }
}

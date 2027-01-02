fn@<u, v, w> visit[
    B: Int -> Type@<u>,
    C: (i: Int, a: B(i)) -> Type@<v>,
    W: (i: Int, a: B(i), y: C(i, a)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    change: (i: Int, a: B(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i, a)) -> W(i, a, y),
    seed: (i: Int, a: B(i)) -> C(i, a),
    back: (i: Int, a: B(i), y: C(i, a), w: W(i, a, y)) -> C(i, change(i, a)),
    k: (i: Int, a: B(i)) -> C(i, change(i, a)),
) -> C(n, change(n, p)) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { value: let x, rest: let tail } => {
            let y = visit[i => B(n), (i, a) => C(n, p), (i, a, r) => W(n, p, r)](
                tail, x, change(n, p), (i, a) => a,
                (i, a, r) => prove(n, p, r),
                (i, a) => seed(n, p),
                (i, a, r, w) => r,
                (i, a) => seed(n, p),
            );
            back(n, p, y, prove(n, p, y))
        },
    }
}

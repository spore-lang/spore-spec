fn@<u, v, w> walk[
    B: Int -> Type@<u>,
    C: (i: Int, a: B(i)) -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i, a)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    first: (i: Int) -> B(i),
    next: (i: Int) -> B(i),
    bring: (i: Int, a: B(i), y: C(i, a)) -> C(i, a),
    prove: (i: Int, a: B(i), y: C(i, a)) -> D(i, a, y),
    alt: (i: Int, a: B(i)) -> C(i, next(i)),
    step: (i: Int, a: B(i), y: C(i, a), d: D(i, a, y)) -> C(i, first(i)),
    k: (i: Int, a: B(i)) -> C(i, first(i)),
) -> C(n, first(n)) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            let y = bring(n, next(n), bring(n, first(n), walk[B, C, D](
                tail, n, p, next, first, bring, prove, k,
                (i, a, r, d) => alt(i, next(i)),
                (i, a) => alt(i, next(i)),
            )));
            step(n, next(n), y, prove(n, next(n), y))
        },
    }
}

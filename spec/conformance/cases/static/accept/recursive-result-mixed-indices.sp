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
    mix: (i: Int, a: B(i), x: C(i, a), y: C(i, a)) -> C(i, a),
    k: (i: Int, a: B(i)) -> C(i, change(i, a)),
) -> Option[C(n, change(n, p))] {
    match xs {
        List[Int].Empty {} => Option[C(n, change(n, p))].Some { value: k(n, p) },
        List[Int].Item { value: let x, rest: let tail } => {
            let left = visit[i => B(n), (i, a) => C(n, p), (i, a, r) => W(n, p, r)](
                tail, x, change(n, p), (i, a) => a,
                (i, a, r) => prove(n, p, r),
                (i, a) => seed(n, p),
                (i, a, r, w) => r,
                (i, a, l, r) => mix(n, p, l, r),
                (i, a) => seed(n, p),
            );
            let right = visit[B, C, W](tail, n, p, change, prove, seed, back, mix, k);
            match left {
                Option[C(n, p)].Some { value: let l } => match right {
                    Option[C(n, change(n, p))].Some { value: let r } => {
                        let raised = back(n, p, l, prove(n, p, l));
                        Option[C(n, change(n, p))].Some { value: mix(n, change(n, p), raised, r) }
                    },
                    Option[C(n, change(n, p))].None {} => Option[C(n, change(n, p))].None {},
                },
                Option[C(n, p)].None {} => Option[C(n, change(n, p))].None {},
            }
        },
    }
}

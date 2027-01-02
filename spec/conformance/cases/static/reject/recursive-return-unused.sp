fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: (i: Int, a: B(i)) -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i, a)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    prove: (i: Int, a: B(i), y: C(i, a)) -> D(i, a, y),
    step: (i: Int, a: B(i), y: C(i, a), d: D(i, a, y)) -> C(i, a),
    k: (i: Int, a: B(i)) -> C(i, a),
) -> C(n, p) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            let y = fold[B, C, D](tail, n, p, prove, step, k);
            let bad = step(n, p, y, prove(n, p, k(n, p)));
            let proof = prove(n, p, y);
            step(n, p, y, proof)
        },
    }
}

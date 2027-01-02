fn@<u, v, w, z> fold[
    B: Int -> Type@<u>,
    C: (i: Int, a: B(i)) -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i, a)) -> Type@<w>,
    E: (i: Int, a: B(i), y: C(i, a), d: D(i, a, y)) -> Type@<z>,
](
    xs: List[Int], n: Int, p: B(n),
    prove: (i: Int, a: B(i), y: C(i, a)) -> D(i, a, y),
    choose: (i: Int, a: B(i), y: C(i, a)) -> D(i, a, y),
    more: (i: Int, a: B(i), y: C(i, a), d: D(i, a, y)) -> E(i, a, y, d),
    step: (i: Int, a: B(i), y: C(i, a), d: D(i, a, y), e: E(i, a, y, d)) -> C(i, a),
    k: (i: Int, a: B(i)) -> C(i, a),
) -> C(n, p) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            let y = fold[B, C, D, E](tail, n, p, prove, choose, more, step, k);
            let proof = prove(n, p, y);
            let witness = more(n, p, y, proof);
            step(n, p, y, choose(n, p, y), witness)
        },
    }
}

fn@<u, v> fold[
    B: Int -> Type@<u>,
    C: (i: Int, a: B(i)) -> Type@<v>,
](
    xs: List[Int], n: Int, p: B(n),
    join: (i: Int, a: B(i), x: C(i, a), y: C(i, a)) -> C(i, a),
    alt: (i: Int, a: B(i)) -> C(i, a),
    k: (i: Int, a: B(i)) -> C(i, a),
) -> C(n, p) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            join(
                n, p,
                join(
                    n, p,
                    fold[B, C](tail, n, p, join, alt, k),
                    fold[B, C](tail, n, p, join, k, alt),
                ),
                fold[B, C](tail, n, p, join, alt, k),
            )
        },
    }
}

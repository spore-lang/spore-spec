fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: Int -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    take: (i: Int, a: B(i), y: C(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i)) -> D(i, a, y),
    join: (i: Int, a: B(i), y: C(i), d: D(i, a, y)) -> C(i),
    alt: (i: Int, a: B(i)) -> C(i),
    k: (i: Int, a: B(i)) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            let left = fold[B, C, D](tail, n, p, prove, prove, join, alt, k);
            let right = fold[B, C, D](tail, n, p, take, prove, join, k, alt);
            let b = take(n, p, left);
            let proof = prove(n, b, right);
            join(n, b, right, proof)
        },
    }
}

fn@<u, v> fold[
    C: Int -> Type@<u>,
    D: (i: Int, x: C(i)) -> Type@<v>,
](
    xs: List[Int], n: Int,
    prove: (i: Int, x: C(i)) -> D(i, x),
    use: (i: Int, x: C(i), d: D(i, x)) -> C(i),
    alt: (i: Int) -> C(i),
    k: (i: Int) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n),
        List[Int].Item { rest: let tail, ... } => {
            let x = fold[C, D](tail, n, prove, use, alt, k);
            let z = prove(n, x);
            let y = fold[C, D](tail, n, prove, use, alt, k);
            use(n, y, z)
        },
    }
}

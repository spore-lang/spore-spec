fn@<u, v> fold[
    C: Int -> Type@<u>,
    D: (i: Int, x: C(i)) -> Type@<v>,
](
    xs: List[Int], n: Int,
    prove: (i: Int, x: C(i)) -> D(i, x),
    use: (i: Int, x: C(i), d: D(i, x)) -> C(i),
    alt: (i: Int) -> C(i),
    k: (i: Int) -> C(i),
) -> Option[C(n)] {
    match xs {
        List[Int].Empty {} => Option[C(n)].Some { value: k(n) },
        List[Int].Item { rest: let tail, ... } => {
            let a = fold[C, D](tail, n, prove, use, alt, k);
            let b = fold[C, D](tail, n, prove, use, k, alt);
            match a {
                Option[C(n)].Some { value: let x } => {
                    let proof = match a {
                        Option[C(n)].Some { value: let y } => prove(n, y),
                        Option[C(n)].None {} => prove(n, x),
                    };
                    Option[C(n)].Some { value: use(n, x, proof) }
                },
                Option[C(n)].None {} => b,
            }
        },
    }
}

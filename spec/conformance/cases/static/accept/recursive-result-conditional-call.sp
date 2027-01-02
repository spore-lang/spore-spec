fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: Int -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i)) -> Type@<w>,
](
    xs: List[Int], ok: Bool, n: Int, p: B(n),
    take: (i: Int, a: B(i), y: C(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i)) -> D(i, a, y),
    join: (i: Int, a: B(i), y: C(i), d: D(i, a, y)) -> C(i),
    alt: (i: Int, a: B(i)) -> C(i),
    k: (i: Int, a: B(i)) -> C(i),
) -> Option[C(n)] {
    match xs {
        List[Int].Empty {} when (ok) => Option[C(n)].Some { value: k(n, p) },
        List[Int].Empty {} => Option[C(n)].None {},
        List[Int].Item { rest: let tail, ... } => {
            let left = fold[B, C, D](tail, ok, n, p, take, prove, join, alt, k);
            match left {
                Option[C(n)].Some { value: let x } => match fold[B, C, D](
                    tail, true, n, p, take, prove, join, k, alt,
                ) {
                    Option[C(n)].None {} => Option[C(n)].None {},
                    Option[C(n)].Some { value: let y } => {
                        let b = take(n, p, x);
                        let proof = prove(n, b, y);
                        Option[C(n)].Some { value: join(n, b, y, proof) }
                    },
                },
                Option[C(n)].None {} => Option[C(n)].None {},
            }
        },
    }
}

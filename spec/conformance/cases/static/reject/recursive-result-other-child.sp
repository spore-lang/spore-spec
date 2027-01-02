type Tree {
    cases {
        Leaf { pub field value: Int; }
        Fork { pub field branch: Bool -> Tree; }
    }
}

fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: Int -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i)) -> Type@<w>,
](
    xs: Tree, n: Int, p: B(n),
    take: (i: Int, a: B(i), y: C(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i)) -> D(i, a, y),
    join: (i: Int, a: B(i), y: C(i), d: D(i, a, y)) -> C(i),
    alt: (i: Int, a: B(i)) -> C(i),
    k: (i: Int, a: B(i)) -> C(i),
) -> Option[C(n)] {
    match xs {
        Tree.Leaf { value: 0 } => Option[C(n)].None {},
        Tree.Leaf { ... } => Option[C(n)].Some { value: k(n, p) },
        Tree.Fork { branch: let next } => {
            let left = fold[B, C, D](next(true), n, p, take, prove, join, alt, k);
            let right = fold[B, C, D](next(false), n, p, take, prove, join, alt, k);
            match left {
                Option[C(n)].Some { value: let x } => match right {
                    Option[C(n)].Some { value: let y } => {
                        let b = take(n, p, x);
                        let proof = prove(n, b, x);
                        Option[C(n)].Some { value: join(n, b, y, proof) }
                    },
                    Option[C(n)].None {} => Option[C(n)].None {},
                },
                Option[C(n)].None {} => Option[C(n)].None {},
            }
        },
    }
}

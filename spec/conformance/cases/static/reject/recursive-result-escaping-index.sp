type@<u> Outcome[A: Type@<u>] {
    cases {
        Found { pub field item: A; }
        Absent {}
    }
}

fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: Int -> Type@<v>,
    D: (i: Int, a: B(i), y: C(i)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    take: (i: Int, a: B(i), y: C(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i)) -> D(i, a, y),
    other: (i: Int, a: B(i), y: C(i)) -> D(i, a, y),
    join: (i: Int, a: B(i), y: C(i), d: D(i, a, y)) -> C(i),
    alt: (i: Int, a: B(i)) -> C(i),
    k: (i: Int, a: B(i)) -> C(i),
) -> Outcome[C(n)] {
    match xs {
        List[Int].Empty {} => Outcome[C(n)].Found { item: k(n, p) },
        List[Int].Item { rest: let tail, ... } => {
            let left = fold[B, C, D](tail, n, p, take, prove, other, join, alt, k);
            let right = fold[B, C, D](tail, n, p, take, prove, other, join, k, alt);
            let x = match left {
                Outcome[C(n)].Found { item: let a } => a,
                Outcome[C(n)].Absent {} => k(n, p),
            };
            let a = match right {
                Outcome[C(n)].Absent {} => p,
                Outcome[C(n)].Found { item: let b } => take(n, p, b),
            };
            let proof = match right {
                Outcome[C(n)].Found { item: let y } => prove(n, a, y),
                Outcome[C(n)].Absent {} => other(n, a, x),
            };
            Outcome[C(n)].Found { item: join(n, a, x, proof) }
        },
    }
}

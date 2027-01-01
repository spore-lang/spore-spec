module measure {
    open fn last(xs: List[Int], n: Int) -> Int {
        match xs {
            List[Int].Empty {} => n,
            List[Int].Item { value: let v, rest: let tail } => last(tail, v),
        }
    }
    pub open fn index(xs: List[Int], n: Int) -> Int { last(xs, n) }
}

fn skip(x: Int) -> Bool {
    match x {
        0 => true,
        _ => false,
    }
}

fn@<u, v, w, z> fold[
    B: Int -> Type@<u>,
    D: (i: Int, a: B(i)) -> Type@<v>,
    C: (i: Int, a: B(i), b: D(i, a)) -> Type@<w>,
    W: (i: Int, a: B(i), b: D(i, a), y: C(i, a, b)) -> Type@<z>,
](
    xs: List[Int], n: Int,
    p: B(measure.index(xs, n)), q: D(measure.index(xs, n), p),
    bump: (i: Int, a: B(i)) -> B(i),
    move: (i: Int, a: B(i), b: D(i, a)) -> D(i, bump(i, a)),
    prove: (i: Int, a: B(i), b: D(i, a), y: C(i, a, b)) -> W(i, a, b, y),
    step: (i: Int, a: B(i), b: D(i, a), y: C(i, a, b), d: W(i, a, b, y)) -> C(i, a, b),
    seed: (i: Int, a: B(i), b: D(i, a)) -> C(i, a, b),
    k: (i: Int, a: B(i), b: D(i, a)) -> C(i, bump(i, a), move(i, a, b)),
) -> C(measure.index(xs, n), bump(measure.index(xs, n), p), move(measure.index(xs, n), p, q)) {
    match xs {
        List[Int].Empty {} => k(n, p, q),
        List[Int].Item { value: let v, rest: let tail } when skip(v) =>
            fold[B, D, C, W](tail, v, p, q, bump, move, prove, step, seed, k),
        List[Int].Item { value: let v, rest: let tail } => {
            let y = fold[B, D, C, W](
                tail, v, bump(measure.index(tail, v), p), move(measure.index(tail, v), p, q),
                (i, a) => a, (i, a, b) => b, prove, step, seed, seed,
            );
            let a = bump(measure.index(xs, n), p);
            let b = move(measure.index(xs, n), p, q);
            let d = prove(measure.index(xs, n), a, b, y);
            step(measure.index(xs, n), a, b, y, d)
        },
    }
}

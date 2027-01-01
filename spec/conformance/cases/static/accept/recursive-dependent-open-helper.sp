module values {
    open fn go(xs: List[Int], seed: Int) -> Int {
        match xs {
            List[Int].Empty {} => seed,
            List[Int].Item { value: let x, rest: let tail } => go(tail, x),
        }
    }
    pub open fn latest(xs: List[Int], seed: Int) -> Int { go(xs, seed) }
}

fn even(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Empty {} => true,
        List[Int].Item { rest: let tail, ... } => match even(tail) {
            Bool.True {} => false,
            _ => true,
        },
    }
}

fn nonzero(x: Int) -> Bool {
    match x {
        0 => false,
        _ => true,
    }
}

fn@<u, v, w> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, x: B(i)) -> Type@<v>,
    C: (i: Int, x: B(i), y: D(i, x)) -> Type@<w>,
](
    xs: List[Int], seed: Int,
    p: B(values.latest(xs, seed)),
    q: D(values.latest(xs, seed), p),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
) -> C(values.latest(xs, seed), p, q) {
    match xs {
        List[Int].Item { value: let v, rest: let rest } when even(rest) => match rest {
            List[Int].Item { value: let y, rest: let end } when nonzero(y) =>
                deliver[B, D, C](end, y, p, q, k),
            _ => k(values.latest(rest, v), p, q),
        },
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } => deliver[B, D, C](tail, x, p, q, k),
    }
}

fn latest(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(tail, x),
    }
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
    p: B(latest(xs, seed)),
    q: D(latest(xs, seed), p),
    k: (i: Int, x: B(i), y: D(i, x)) -> C(i, x, y),
) -> C(latest(xs, seed), p, q) {
    match xs {
        List[Int].Item { value: let v, rest: let rest } when even(rest) => match rest {
            List[Int].Item { value: let y, rest: let end } when nonzero(y) =>
                deliver[B, D, C](end, v, p, q, k),
            _ => k(latest(rest, v), p, q),
        },
        List[Int].Empty {} => k(seed, p, q),
        List[Int].Item { value: let x, rest: let tail } => deliver[B, D, C](tail, x, p, q, k),
    }
}

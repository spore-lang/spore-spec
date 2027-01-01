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

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], seed: Int, k: (i: Int) -> C(i),
) -> C(latest(xs, seed)) {
    match xs {
        List[Int].Item { value: let v, rest: let rest } when even(rest) => match rest {
            List[Int].Item { value: let y, rest: let end } when nonzero(y) => deliver[C](end, y, k),
            _ => k(latest(rest, v)),
        },
        List[Int].Empty {} => k(seed),
        List[Int].Item { value: let x, rest: let tail } => deliver[C](tail, x, k),
    }
}

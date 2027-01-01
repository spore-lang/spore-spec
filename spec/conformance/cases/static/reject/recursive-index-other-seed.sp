fn latest(seed: Int, xs: List[Int]) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(x, tail),
    }
}

fn stamp(n: Int) -> Int { n }

fn even(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Empty {} => true,
        List[Int].Item { rest: let tail, ... } => match even(tail) {
            Bool.True {} => false,
            _ => true,
        },
    }
}

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], seed: Int, fast: Bool, k: (i: Int) -> C(i),
) -> C(stamp(latest(seed, xs))) {
    match xs {
        List[Int].Empty {} => k(stamp(seed)),
        List[Int].Item { value: let x, rest: let tail } when fast => deliver[C](tail, x, even(tail), k),
        List[Int].Item { value: let x, rest: let tail } => deliver[C](tail, seed, true, k),
    }
}

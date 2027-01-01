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

fn result(seed: Int, xs: List[Int]) -> Int { latest(xs, seed) }

fn@<u> choose[C: Int -> Type@<u>](
    xs: List[Int], enabled: Bool, seed: Int, k: (i: Int) -> C(i),
) -> C(result(seed, xs)) {
    match xs {
        List[Int].Item { value: let x, rest: let tail } when even(tail) => match enabled {
            Bool.True {} when even(xs) => k(result(seed, tail)),
            _ => k(latest(tail, x)),
        },
        List[Int].Item { value: let y, rest: let rest } => k(result(y, rest)),
        List[Int].Empty {} => k(seed),
    }
}

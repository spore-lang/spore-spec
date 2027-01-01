fn trim(xs: List[Int]) -> List[Int] {
    match xs {
        List[Int].Item { value: 0, rest: let tail } => trim(tail),
        _ => xs,
    }
}

fn first(xs: List[Int]) -> Int {
    match xs {
        List[Int].Item { value: let x, ... } => x,
        _ => 0,
    }
}

fn next(xs: List[Int]) -> Int {
    match trim(xs) {
        List[Int].Item { rest: let tail, ... } => first(trim(tail)),
        _ => 0,
    }
}

fn@<u> choose[C: Int -> Type@<u>](
    xs: List[Int], a: Bool, b: Bool, k: (i: Int) -> C(i),
) -> C(next(xs)) {
    match xs {
        _ when (a, List[Int].Item { rest: let tail, ... } = trim(xs), b) =>
            match tail {
                _ when (List[Int].Item { value: let y, rest: let end } = trim(tail)) =>
                    if List[Int].Item { value: let z, ... } = trim(end) {
                        k(z)
                    } else {
                        k(first(trim(tail)))
                    },
                _ => k(first(trim(tail))),
            },
        _ => k(next(xs)),
    }
}

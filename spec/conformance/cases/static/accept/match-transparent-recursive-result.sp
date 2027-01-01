fn last(xs: List[Int]) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { value: let x, rest: let tail } => match tail {
            List[Int].Empty {} => [x],
            _ => last(tail),
        },
    }
}

fn wrap(xs: List[Int]) -> List[Int] { last(xs) }

fn first(xs: List[Int]) -> Int {
    match xs {
        List[Int].Item { value: let v, ... } => v,
        _ => 0,
    }
}

fn@<u> select[C: Int -> Type@<u>](
    xs: List[Int], k: (y: Int) -> C(y),
) -> C(first(last(xs))) {
    match wrap(xs) {
        List[Int].Item { value: let x, ... } => k(x),
        List[Int].Empty {} => k(0),
    }
}

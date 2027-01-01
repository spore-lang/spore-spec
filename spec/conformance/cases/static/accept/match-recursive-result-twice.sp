fn last(xs: List[Int]) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { value: let x, rest: let tail } => match tail {
            List[Int].Empty {} => [x],
            _ => last(tail),
        },
    }
}

fn tag(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Item { ... } => true,
        _ => false,
    }
}

fn both(xs: List[Int]) -> Bool {
    if tag(last(xs)) { tag(last(xs)) } else { false }
}

fn@<u> choose[C: Bool -> Type@<u>](xs: List[Int], k: (i: Bool) -> C(i)) -> C(both(xs)) {
    match last(xs) {
        List[Int].Item { ... } => k(true),
        List[Int].Empty {} => k(false),
    }
}

fn single(xs: List[Int]) -> Int {
    match xs {
        List[Int].Item { value: let x, rest: List[Int].Empty {} } => x,
        _ => 9,
    }
}

fn proof(xs: List[Int], ys: List[Int]) -> (single(xs) ~= single(xs)) {
    match xs {
        List[Int].Item { value: let x, rest: List[Int].Empty {} } => refl(x),
        _ => refl(single(xs)),
    }
}

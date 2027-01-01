fn first() -> Int { 0 }

fn head(xs: List[Int]) -> Int {
    match xs {
        List[Int].Empty {} => first(),
        List[Int].Item { value: 0, rest: let tail } => head(tail),
        List[Int].Item { value: let v, ... } => v,
    }
}

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], k: (i: Int) -> C(i),
) -> C(head(xs)) {
    match xs {
        List[Int].Empty {} => k(0),
        List[Int].Item { value: 0, rest: let tail } => deliver[C](tail, k),
        _ => k(head(xs)),
    }
}

fn rotate(xs: List[Int], current: Int, last: Int) -> Int {
    match xs {
        List[Int].Empty {} => current,
        List[Int].Item { value: let v, rest: let tail } => rotate(tail, last, v),
    }
}

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], current: Int, last: Int, k: (i: Int) -> C(i),
) -> C(match xs {
    List[Int].Empty {} => current,
    List[Int].Item { value: let v, rest: let tail } => rotate(tail, last, v),
}) {
    match xs {
        List[Int].Empty {} => k(current),
        List[Int].Item { value: let v, rest: let tail } => deliver[C](tail, last, last, k),
    }
}

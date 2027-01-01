fn nonzero(x: Int) -> Bool {
    match x { 0 => false, _ => true, }
}

fn rotate(xs: List[Int], current: Int, last: Int) -> Int {
    match xs {
        List[Int].Empty {} => current,
        List[Int].Item { value: let v, rest: let tail } when nonzero(v) => rotate(tail, last, v),
        _ => current,
    }
}

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], current: Int, last: Int, k: (i: Int) -> C(i),
) -> C(match xs {
    List[Int].Empty {} => current,
    List[Int].Item { value: let v, rest: let tail } when nonzero(v) => rotate(tail, last, v),
    _ => current,
}) {
    match xs {
        List[Int].Empty {} => k(current),
        List[Int].Item { value: let v, rest: let tail } when nonzero(v) => deliver[C](tail, last, v, k),
        _ => k(rotate(xs, current, last)),
    }
}

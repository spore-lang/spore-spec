fn weave(xs: List[Int], ys: List[Int]) -> List[Int] {
    match xs {
        List[Int].Empty {} => ys,
        List[Int].Item { rest: let tail, ... } => weave(ys, tail),
    }
}

fn@<u> deliver[C: List[Int] -> Type@<u>](
    xs: List[Int], ys: List[Int], k: (i: List[Int]) -> C(i),
) -> C(weave(xs, ys)) {
    match xs {
        List[Int].Empty {} => k(ys),
        List[Int].Item { rest: let tail, ... } => deliver[C](ys, tail, k),
    }
}

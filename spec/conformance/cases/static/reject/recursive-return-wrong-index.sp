fn@<u> fold[C: Int -> Type@<u>](
    xs: List[Int], n: Int,
    step: (i: Int, y: C(i)) -> C(i),
    k: (i: Int) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n),
        List[Int].Item { rest: let tail, ... } =>
            step(n, fold[C](tail, 1, step, k)),
    }
}

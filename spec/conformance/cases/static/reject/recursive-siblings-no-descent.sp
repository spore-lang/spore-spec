fn@<u> fold[C: Int -> Type@<u>](
    xs: List[Int], n: Int,
    join: (i: Int, x: C(i), y: C(i)) -> C(i),
    k: (i: Int) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n),
        List[Int].Item { rest: let tail, ... } =>
            join(n, fold[C](tail, n, join, k), fold[C](xs, n, join, k)),
    }
}

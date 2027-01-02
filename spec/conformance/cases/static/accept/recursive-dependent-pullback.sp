fn@<u> down[F: Int -> Type@<u>](xs: List[Int], n: Int, k: (i: Int) -> F(i)) -> F(n) {
    match xs {
        List[Int].Empty {} => k(n),
        List[Int].Item { value: let x, rest: let tail } => down[i => F(n)](tail, x, i => k(n)),
    }
}

fn weave(xs: List[Int], ys: List[Int], use: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => ys,
        List[Int].Item { value: let x, ... } =>
            List[Int].Item { value: use(x), rest: weave(ys, xs, t => use(t)) },
    }
}

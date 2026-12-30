fn copy(xs: List[Int], use: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { rest: let ys, value: let x } =>
            List[Int].Item { value: use(x), rest: copy(ys, t => use(t)) },
    }
}

fn direct(xs: List[Int], use: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { rest: let ys, value: let x } =>
            List[Int].Item { value: use(x), rest: direct(ys, use) },
    }
}

fn proof(x: Int, y: Int) -> (copy([x, y], t => t) ~= direct([x, y], t => t)) {
    refl([x, y])
}

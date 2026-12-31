fn weave(xs: List[Int], ys: List[Int], use: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => ys,
        List[Int].Item { value: let x, rest: let tail } =>
            List[Int].Item { value: use(x), rest: weave(ys, tail, t => use(t)) },
    }
}

fn direct(xs: List[Int], ys: List[Int], use: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => ys,
        List[Int].Item { value: let x, rest: let tail } =>
            List[Int].Item { value: use(x), rest: direct(ys, tail, use) },
    }
}

fn proof(x: Int, y: Int, z: Int) -> (
    weave([x, z], [y], t => t) ~= direct([x, z], [y], t => t)
) {
    refl([x, y, z])
}

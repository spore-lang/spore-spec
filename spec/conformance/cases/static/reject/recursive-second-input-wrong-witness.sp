fn last(use: Int -> Int, xs: List[Int], fallback: Int) -> Int {
    match xs {
        List[Int].Empty {} => fallback,
        List[Int].Item { value: let x, rest: let tail } => last(t => use(t), tail, use(x)),
    }
}

fn proof(x: Int, y: Int) -> (last(t => t, [x, y], 0) ~= y) { refl(x) }

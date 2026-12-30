fn keep(x: Int) -> Int { x }

fn walk(xs: List[Int], use: Int -> Int) -> Int {
    match xs {
        List[Int].Empty {} => use(7),
        List[Int].Item { rest: let tail, ... } => walk(tail, keep),
    }
}

fn proof(x: Int) -> ([walk([], y => x), walk([x], y => x)] ~= [x, 7]) {
    refl([x, 7])
}

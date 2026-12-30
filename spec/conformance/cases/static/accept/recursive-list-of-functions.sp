fn compose(xs: List[Int -> Int], x: Int) -> Int {
    match xs {
        List[Int -> Int].Empty {} => x,
        List[Int -> Int].Item { value: let f, rest: let tail } => f(compose(tail, x)),
    }
}

fn proof(x: Int, y: Int) -> (compose([(a: Int) => a, (b: Int) => y], x) ~= y) { refl(y) }

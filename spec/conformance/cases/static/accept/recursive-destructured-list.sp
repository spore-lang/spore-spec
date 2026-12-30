fn peel(xs: List[Int], use: Int -> Int) -> Int {
    let packed = (use, xs);
    let (let step, let ys) = packed;
    match ys {
        List[Int].Empty {} => step(7),
        List[Int].Item { rest: let tail, ... } => peel(tail, step),
    }
}

fn proof(x: Int) -> (peel([x], t => x) ~= x) { refl(x) }

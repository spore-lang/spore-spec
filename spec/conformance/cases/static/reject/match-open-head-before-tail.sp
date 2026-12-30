fn find(xs: List[Int]) -> Int {
    match xs {
        List[Int].Item { value: 0, rest: List[Int].Empty {} } => 1,
        _ => 2,
    }
}

fn proof(x: Int) -> (find([x, 1]) ~= 2) { refl(2) }

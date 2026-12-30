fn head(xs: List[Int]) -> Int {
    match xs {
        List[Int].Item { value: let n, ... } => n,
        List[Int].Empty {} => 0,
    }
}

fn proof(xs: List[Int], ys: List[Int]) -> (head(xs) ~= head(xs)) {
    let saved = xs;
    let pair = (ys, saved);
    match pair {
        (_, List[Int].Item { value: let n, ... }) => refl(n),
        (_, List[Int].Empty {}) => refl(0),
    }
}

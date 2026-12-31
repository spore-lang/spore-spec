fn first(pair: (: List[Int], : List[Int])) -> Int {
    match pair {
        (List[Int].Item { value: let x, ... }, _) => x,
        _ => 0,
    }
}

fn proof(pair: (: List[Int], : List[Int])) -> (first(pair) ~= first(pair)) {
    match pair {
        (List[Int].Item { value: let x, ... }, List[Int].Item { value: let y, ... }) => refl(y),
        _ => refl(first(pair)),
    }
}

fn split(xs: List[Int], d: Int) -> (: List[Int], : Int) {
    match xs {
        List[Int].Empty {} => (List[Int].Empty {}, d),
        List[Int].Item { rest: let tail, value: let head } => (tail, head),
    }
}

fn proof(xs: List[Int], d: Int) -> (split(xs, d) ~= split(xs, d)) {
    match xs {
        List[Int].Empty {} => refl((List[Int].Empty {}, d)),
        List[Int].Item { rest: let rest, value: let x } => refl((rest, x)),
    }
}

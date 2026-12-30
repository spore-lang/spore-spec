fn select(xs: List[Int], d: Int) -> Int {
    match xs {
        List[Int].Empty {} => d,
        List[Int].Item { value: let x, rest: List[Int].Empty {} } => x,
        List[Int].Item { value: _, rest: List[Int].Item { value: let y, rest: _ } } => y,
    }
}

fn second(xs: List[Int], d: Int) -> Int {
    match xs {
        List[Int].Empty {} => d,
        List[Int].Item { value: let first, rest: let tail } =>
            match tail {
                List[Int].Empty {} => first,
                List[Int].Item { value: let next, rest: _ } => next,
            },
    }
}

fn proof(xs: List[Int], d: Int) -> (select(xs, d) ~= second(xs, d)) {
    match xs {
        List[Int].Empty {} => refl(d),
        List[Int].Item { value: let x, rest: List[Int].Empty {} } => refl(x),
        List[Int].Item { value: _, rest: List[Int].Item { value: let y, rest: _ } } => refl(1),
    }
}

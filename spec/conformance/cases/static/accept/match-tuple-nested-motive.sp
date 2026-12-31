fn choose(flag: Bool, xs: List[Int], d: Int) -> Int {
    match (flag, xs) {
        (Bool.True {}, List[Int].Item { value: let x, rest: _ }) => x,
        (Bool.True {}, List[Int].Empty {}) => 0,
        (Bool.False {}, _) => d,
    }
}

fn nested(flag: Bool, xs: List[Int], d: Int) -> Int {
    match flag {
        Bool.True {} => match xs {
            List[Int].Item { value: let x, rest: _ } => x,
            List[Int].Empty {} => 0,
        },
        Bool.False {} => d,
    }
}

fn proof(flag: Bool, xs: List[Int], d: Int) -> (choose(flag, xs, d) ~= nested(flag, xs, d)) {
    match flag {
        Bool.True {} => match xs {
            List[Int].Item { value: let x, rest: _ } => refl(x),
            List[Int].Empty {} => refl(0),
        },
        Bool.False {} => refl(d),
    }
}

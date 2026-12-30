fn choose(pair: (: Bool, : List[Int]), d: Int) -> Int {
    match pair {
        (Bool.True {}, List[Int].Item { value: let x, rest: _ }) => x,
        (Bool.True {}, List[Int].Empty {}) => 0,
        (Bool.False {}, _) => d,
    }
}

fn nested(pair: (: Bool, : List[Int]), d: Int) -> Int {
    match pair {
        (let flag, let xs) => match flag {
            Bool.True {} => match xs {
                List[Int].Item { value: let x, ... } => x,
                List[Int].Empty {} => 0,
            },
            Bool.False {} => d,
        },
    }
}

fn proof(pair: (: Bool, : List[Int]), d: Int) -> (choose(pair, d) ~= nested(pair, d)) {
    match pair {
        (Bool.True {}, List[Int].Item { value: let x, rest: _ }) => refl(x),
        (Bool.True {}, List[Int].Empty {}) => refl(0),
        (Bool.False {}, _) => refl(d),
    }
}

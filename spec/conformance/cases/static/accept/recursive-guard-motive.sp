fn forward(n: Nat, use: Int -> Int) -> (Int -> Int) {
    match n {
        Nat.Zero {} => use,
        Nat.Succ { previous: let k } => forward(k, t => use(t)),
    }
}

fn select(xs: List[Int], enabled: Bool, d: Int) -> Int {
    match xs {
        List[Int].Item { value: let x, rest: let tail }
            when (enabled, List[Int].Item { value: let y, ... } = tail) =>
                forward(Nat.Succ { previous: Nat.Zero {} }, t => y)(x),
        List[Int].Item { value: let x, ... } => x,
        List[Int].Empty {} => d,
    }
}

fn nested(xs: List[Int], enabled: Bool, d: Int) -> Int {
    match xs {
        List[Int].Item { value: let x, rest: let tail } => match enabled {
            Bool.True {} => match tail {
                List[Int].Item { value: let y, ... } => y,
                List[Int].Empty {} => x,
            },
            _ => x,
        },
        List[Int].Empty {} => d,
    }
}

fn proof(xs: List[Int], enabled: Bool, d: Int) -> (select(xs, enabled, d) ~= nested(xs, enabled, d)) {
    match xs {
        List[Int].Item { value: let x, rest: let tail }
            when (enabled, List[Int].Item { value: let y, ... } = tail) => refl(y),
        List[Int].Item { value: let x, rest: let tail } => match enabled {
            Bool.True {} => match tail {
                List[Int].Item { value: let z, ... } => refl(z),
                List[Int].Empty {} => refl(x),
            },
            _ => refl(x),
        },
        List[Int].Empty {} => refl(d),
    }
}

fn repeat(n: Nat, use: Int -> Int) -> (Int -> Int) {
    match n {
        Nat.Zero {} => use,
        Nat.Succ { previous: let k } => repeat(k, y => use(y)),
    }
}

fn update(xs: List[Int], d: Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => [d],
        List[Int].Item { value: let x, rest: let tail } =>
            List[Int].Item {
                value: repeat(Nat.Succ { previous: Nat.Zero {} }, t => d)(x),
                rest: tail,
            },
    }
}

fn replace(xs: List[Int], d: Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => [d],
        List[Int].Item { value: _, rest: let tail } => List[Int].Item { value: d, rest: tail },
    }
}

fn proof(xs: List[Int], d: Int) -> (update(xs, d) ~= replace(xs, d)) {
    match xs {
        List[Int].Empty {} => refl([d]),
        List[Int].Item { value: _, rest: let tail } => refl(List[Int].Item { value: d, rest: tail }),
    }
}

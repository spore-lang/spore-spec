module parity {
    fn even(xs: List[Int]) -> Bool {
        match xs {
            List[Int].Empty {} => true,
            List[Int].Item { rest: let tail, ... } => match even(tail) {
                Bool.True {} => false,
                _ => true,
            },
        }
    }

    pub open fn test(xs: List[Int]) -> Bool { even(xs) }
}

fn@<u> choose[C: Bool -> Type@<u>](xs: List[Int], k: (i: Bool) -> C(i)) -> C(parity.test(xs)) {
    match xs {
        _ when parity.test(xs) => k(true),
        _ => k(parity.test(xs)),
    }
}

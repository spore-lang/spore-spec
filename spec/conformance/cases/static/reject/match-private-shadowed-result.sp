module flags {
    fn any(xs: List[Bool]) -> Bool {
        match xs {
            List[Bool].Empty {} => false,
            List[Bool].Item { value: Bool.True {}, ... } => true,
            List[Bool].Item { rest: let tail, ... } => any(tail),
        }
    }

    pub open fn test(b: Bool) -> Bool { any([false, b]) }
}

fn@<u> choose[C: Bool -> Type@<u>](b: Bool, k: (i: Bool) -> C(i)) -> C(b) {
    match b {
        _ when flags.test(b) => k(b),
        _ => match b {
            Bool.True {} when flags.test(b) => k(false),
            _ => k(b),
        },
    }
}

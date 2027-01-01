module bits {
    open fn flip(b: Bool) -> Bool {
        match b {
            Bool.True {} => false,
            _ => true,
        }
    }
    pub open fn via(b: Bool) -> Bool { flip(b) }
}

fn outer(b: Bool) -> Bool { bits.via(b) }

fn@<u> check[C: Bool -> Type@<u>](b: Bool, k: (x: Bool) -> C(x)) -> C(outer(b)) {
    match b {
        Bool.True {} => k(false),
        _ => k(true),
    }
}

module nested {
    fn sealed(b: Bool) -> Bool { b }
    open fn forget(b: Bool) -> Int { 7 }
    pub open fn through(b: Bool) -> Int { forget(sealed(b)) }
}

fn@<u> check[C: Int -> Type@<u>](b: Bool, k: (x: Int) -> C(x)) -> C(nested.through(b)) {
    k(7)
}

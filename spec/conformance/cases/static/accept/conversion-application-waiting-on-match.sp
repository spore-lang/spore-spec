module nested {
    fn flag(b: Bool) -> Bool { b }
    open fn get(x: Int) -> (Int -> Int) { (y: Int) => x }
    pub open fn choose(b: Bool, x: Int) -> Int {
        let f = if flag(b) { get(x) } else { get(0) };
        f(x)
    }
}

fn proof(b: Bool, x: Int) -> (nested.choose(b, x) ~= nested.choose(b, x)) {
    refl(nested.choose(b, x))
}

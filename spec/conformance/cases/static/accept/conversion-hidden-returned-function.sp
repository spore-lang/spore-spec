module nested {
    fn captured(x: Int) -> (Int -> Int -> Int) { (y: Int) => (z: Int) => z }
    pub open fn app(x: Int, y: Int) -> Int { captured(x)(y)(x) }
}

fn proof(x: Int, y: Int) -> (nested.app(x, y) ~= nested.app(x, y)) {
    refl(nested.app(x, y))
}

module nested {
    fn captured(x: Int) -> (Int -> Int) { (y: Int) => x }
    pub open fn app(x: Int, y: Int) -> Int { let result = captured(x)(y); result }
}

fn proof(x: Int, y: Int) -> (nested.app(x, y) ~= nested.app(x, y)) {
    refl(nested.app(x, y))
}

module nested {
    fn captured(x: Int) -> (Int -> Int) { (y: Int) => x }
    pub open fn app(x: Int, y: Int) -> Int { captured(x)(y) }
}

fn proof(x: Int, y: Int) -> (nested.app(x, y) ~= nested.app(x, 0)) {
    refl(nested.app(x, y))
}

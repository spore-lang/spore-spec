module nested {
    fn captured(x: Int, y: Int) -> Int { x }
    pub open fn app(x: Int, y: Int) -> Int { captured(x, y) }
}

fn proof(x: Int, y: Int) -> (nested.app(x, y) ~= nested.app(x, y)) {
    refl(nested.app(x, y))
}

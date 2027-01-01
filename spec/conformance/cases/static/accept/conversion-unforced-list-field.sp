module nested {
    fn sealed(x: Int) -> Int { x }
    pub open fn project(x: Int) -> List[Int] { [sealed(x)] }
}

fn proof(x: Int) -> (nested.project(x) ~= nested.project(x)) {
    refl(nested.project(x))
}

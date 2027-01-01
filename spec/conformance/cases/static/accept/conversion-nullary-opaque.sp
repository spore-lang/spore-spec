module choice {
    open fn select(xs: List[Int]) -> Int { 0 }
    fn hidden() -> Int { 11 }
    pub open fn via(x: Int) -> Int { hidden() }
}

fn proof(x: Int, y: Int) -> (choice.via(x) ~= choice.via(y)) {
    refl(choice.via(x))
}

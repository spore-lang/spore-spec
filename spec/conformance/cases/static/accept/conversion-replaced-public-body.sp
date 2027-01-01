module choice {
    open fn select(xs: List[Int]) -> Int {
        match xs {
            List[Int].Empty {} => 17,
            List[Int].Item { rest: let tail, ... } => select(tail),
        }
    }
    fn hidden() -> Int { select([1]) }
    pub open fn via(x: Int) -> Int {
        match select([]) {
            0 => 0,
            _ => hidden(),
        }
    }
}

fn proof(x: Int, y: Int) -> (choice.via(x) ~= choice.via(y)) {
    refl(choice.via(x))
}

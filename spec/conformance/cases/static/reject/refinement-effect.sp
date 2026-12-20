type Outcome { cases { case Ok { pub field value: Int; } case Err; } }
fn read_next(cell: Ref[Int]) ~> Outcome { Outcome.Ok { value: Ref.get(cell) } }
fn unstable(cell: Ref[Int]) -> Type {
    Int when (Outcome.Ok { ... } = read_next(cell))
}

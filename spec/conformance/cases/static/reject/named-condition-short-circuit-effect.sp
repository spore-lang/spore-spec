type Outcome { cases { case Ok { pub field value: Int; } case Err; } }
fn read_next(cell: Ref[Int]) ~> Outcome { Outcome.Ok { value: Ref.get(cell) } }
fn bad(cell: Ref[Int], b: Bool) ~> Int {
    if h: (b, Outcome.Ok { ... } = read_next(cell)) { 1 } else { 0 }
}

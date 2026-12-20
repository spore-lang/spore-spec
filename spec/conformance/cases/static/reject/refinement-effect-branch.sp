type Outcome { cases { case Ok { pub field value: Int; } case Err; } }
fn read_next(cell: Ref[Int]) ~> Outcome { Outcome.Ok { value: Ref.get(cell) } }
static Ready = Outcome when (Outcome.Ok { ... } = self);
fn wrong(cell: Ref[Int]) ~> Ready {
    if Outcome.Ok { ... } = read_next(cell) {
        read_next(cell)
    } else {
        Outcome.Ok { value: 0 }
    }
}

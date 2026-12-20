type Outcome {
    cases {
        case Ok { pub field value: Int; }
        case Err;
    }
}
fn read_next(cell: Ref[Int]) ~> Outcome { Outcome.Ok { value: Ref.get(cell) } }
fn checked(r: Outcome, p: when (Outcome.Ok { ... } = r)) -> Int { 1 }
fn inspect(cell: Ref[Int]) ~> Int {
    let r = read_next(cell);
    if h: Outcome.Ok { ... } = r { checked(r, h) } else { 0 }
}

type Outcome { cases { Ok { pub field value: Int; } Err; } }
fn read_next(cell: Ref[Int]) ~> Outcome { Outcome.Ok { value: Ref.get(cell) } }
fn read(cell: Ref[Int], b: Bool) ~> Int {
    if h: (b, Outcome.Ok { value: let n } = read_next(cell)) { let proof = h; n } else { 0 }
}
fn ratio(d: Int, cell: Ref[Bool]) ~> Int {
    if h: (Int.is_nonzero(d), Ref.get(cell)) { 12 / d } else { 0 }
}
fn stored(d: Int, cell: Ref[Bool]) ~> Int {
    let pair = (d != 0, Ref.get(cell));
    if h: pair { 12 / d } else { 0 }
}
fn unpacked(d: Int, cell: Ref[Bool]) ~> Int {
    let (let ok, _) = (d != 0, Ref.get(cell));
    if h: ok { 12 / d } else { 0 }
}

fn tick(cell: Ref[Int]) ~> Int {
    let next = Ref.get(cell) + 1;
    Ref.set(cell, next);
    next
}
fn bad(cell: Ref[Int]) -> Int { tick(cell) }

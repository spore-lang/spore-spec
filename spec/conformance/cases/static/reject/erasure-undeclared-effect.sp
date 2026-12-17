fn ignore(x: Int) -> Int { 0 }
fn hidden(cell: Ref[Int]) -> Int { ignore(Ref.get(cell)) }

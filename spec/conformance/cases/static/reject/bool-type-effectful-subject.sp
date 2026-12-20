fn read_flag(cell: Ref[Bool]) ~> Bool { Ref.get(cell) }
fn bad(cell: Ref[Bool], h: when (read_flag(cell))) ~> Int { 0 }

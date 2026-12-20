fn by_not_equal(x: Int, y: Int) -> Int { if y != 0 { x / y } else { 0 } }
fn by_equal(x: Int, y: Int) -> Int { if y == 0 { 0 } else { x / y } }
fn by_pattern(x: Int, y: Int) -> Int { if 0 = y { 0 } else { x / y } }
fn by_predicate(x: Int, y: Int) -> Int { if Int.is_nonzero(y) { x / y } else { 0 } }

static Number = Int;
fn check(x: Number, y: Number) -> Bool { Int.same(x, y) }
overload broken { Int.add; check; }

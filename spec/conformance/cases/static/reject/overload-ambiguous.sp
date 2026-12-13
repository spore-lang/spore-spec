type Base { pub field value: Int; }
type Child <: Base { pub field flag: Bool; }
fn left(x: Child, y: Base) -> Int { y.value }
fn right(x: Base, y: Child) -> Bool { y.flag }
overload choose { left; right; }
fn bad(x: Child) -> Int { choose(x, x) }

type Base { pub field value: Int; }
type Child <: Base { pub field flag: Bool; }
effect Read { fn value() -> Int; }
fn exact(x: Child) -[Read]-> Int { perform Read.value() }
fn general(x: Base) -> Int { x.value }
overload choose { general; exact; }
fn pure(x: Child) -> Int { choose(x) }

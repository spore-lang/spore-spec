type Base { pub field value: Int; }
type Child <: Base { pub field flag: Bool; }
fn exact(x: Child) ~> Int { Ref.get(Ref.new(x.value)) }
fn general(x: Base) -> Int { x.value }
overload choose { general; exact; }
fn pure(x: Child) -> Int { choose(x) }

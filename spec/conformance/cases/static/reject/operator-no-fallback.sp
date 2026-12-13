type Base { pub field value: Int; }
type Child <: Base { pub field flag: Bool; }
effect Read { fn value() -> Int; }

fn exact(x: Child, y: Child) -[Read]-> Int { perform Read.value() }
fn general(x: Base, y: Base) -> Int { x.value + y.value }
infixl:60 "++" = overload { general; exact; };
fn pure(x: Child) -> Int { x ++ x }

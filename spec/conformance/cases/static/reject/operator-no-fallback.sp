type Base { pub field value: Int; }
type Child <: Base { pub field flag: Bool; }

fn exact(x: Child, y: Child) ~> Int { Ref.get(Ref.new(x.value + y.value)) }
fn general(x: Base, y: Base) -> Int { x.value + y.value }
infixl:60 "++" = overload { general; exact; };
fn pure(x: Child) -> Int { x ++ x }

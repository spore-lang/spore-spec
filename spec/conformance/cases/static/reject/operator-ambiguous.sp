type Base { pub field n: Int; }
type Child <: Base { pub field flag: Bool; }
fn first(x: Child, y: Base) -> Int { y.n }
fn second(x: Base, y: Child) -> Bool { y.flag }
infixl:60 "++" = overload { first; second; };
fn ambiguous(x: Child) -> Int { x ++ x }

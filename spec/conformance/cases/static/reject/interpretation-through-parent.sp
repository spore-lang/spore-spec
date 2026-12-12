type Parent { as Type@<0> = Int; }
type Child <: Parent;
fn wrong(child: Child, x: child) -> Unit { () }

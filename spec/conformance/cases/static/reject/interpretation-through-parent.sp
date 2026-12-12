type Parent { as type = Int; }
type Child <: Parent;
fn wrong(child: Child, x: child) -> Unit { () }

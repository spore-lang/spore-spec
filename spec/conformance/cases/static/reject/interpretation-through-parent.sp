type Parent { as Int = 1; }
type Child <: Parent;
fn wrong(child: Child) -> Int { child as Int }

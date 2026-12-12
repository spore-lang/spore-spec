type Inner { as fn: (Int -> Int) = n => n; }
type Outer <: Refined[Inner, x => Unit];
fn wrong(outer: Outer) -> Int { outer(42) }

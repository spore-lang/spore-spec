type Count { pub field n: Int; as super = n; }
type Child <: Count;
fn bad(c: Child) -> Int { match c { 0 => 1, _ => 0 } }

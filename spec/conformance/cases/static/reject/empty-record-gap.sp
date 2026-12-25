type Trivial {}
type R { pub field b: Bool; pub field p: Trivial; }
fn bad(x: R) -> Int { match x { R { b: Bool.True {}, ... } => 0 } }

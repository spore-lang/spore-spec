type Never { cases {} }
static Void = Never;
type R { pub field b: Bool; pub field p: Void; }
fn forward(p: Never) -> Void { _ }
fn eliminate(x: R) -> Int { match x { R { b: Bool.True {}, ... } => 0 } }

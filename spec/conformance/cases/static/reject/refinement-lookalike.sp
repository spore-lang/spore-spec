type Wrapper { pub field value: Int; pub field valid: () -> Unit; }
fn wrong(x: Wrapper) -> Int { match x { 47 => 1, _ => 0 } }

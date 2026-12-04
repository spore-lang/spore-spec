type Base { pub field value: Int; }
type Rich { pub field hidden: Int; }
impl Rich <: Base;
fn reveal(value: Base) -> Int { match value { Rich { hidden: let hidden, ... } => hidden, _ => 0 } }

type Base { pub field value: Int; }
type Rich <: Base { pub field hidden: Int; }

fn reveal(value: Base) -> Int { match value { Rich { hidden: let hidden, ... } => hidden, _ => 0 } }

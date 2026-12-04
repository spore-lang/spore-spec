type Base;
type Child ;
impl Child <: Base;
fn constant(value: Base) -> Int { match value { Child {} => 0, _ => 0 } }

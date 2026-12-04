type Operations { pub field keep: Int -> Int; }
type Parent: Operations { pub fn keep(value: Int) -> Int { value } }
type Child ;
impl Child <: Parent;
static wrong: Operations = Child;

type Parent { pub fn identity(value: Int) -> Int { value } }
type Child ;
impl Child <: Parent;
static wrong = Child.identity(1);

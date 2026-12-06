type Parent { pub fn identity(value: Int) -> Int { value } }
type Child <: Parent;

static wrong = Child.identity(1);

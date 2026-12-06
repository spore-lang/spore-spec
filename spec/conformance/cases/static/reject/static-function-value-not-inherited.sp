type Parent { pub static identity: Int -> Int = value => value; }
type Child <: Parent;

static wrong = Child.identity(1);

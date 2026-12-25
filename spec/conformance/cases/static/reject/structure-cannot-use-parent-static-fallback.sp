type Operations { pub field keep: Int -> Int; }
type Parent { pub fn keep(value: Int) -> Int { value } }
type Child <: Parent;
static wrong = Operations { keep: Child.keep };

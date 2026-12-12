type Operations { pub field keep: Int -> Int; }
type Parent { pub static operations: Operations = Operations { keep: x => x }; }
type Child <: Parent;
static wrong: Operations = Child.operations;

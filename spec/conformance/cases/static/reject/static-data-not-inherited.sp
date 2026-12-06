type Parent { pub static step: Int = 1; }
type Child <: Parent;

static wrong = Child.step;

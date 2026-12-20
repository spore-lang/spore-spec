type Parent { pub type Helpers { pub static step: Int = 1; } }
type Child <: Parent;

static wrong = Child.Helpers.step;

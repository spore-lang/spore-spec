type Child;
type Parent { pub static step: Int = 1; }
impl Parent :> Child;
static wrong = Child.step;

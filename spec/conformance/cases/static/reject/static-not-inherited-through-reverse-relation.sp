type Child;
type Parent :> Child { pub static step: Int = 1; }
static wrong = Child.step;

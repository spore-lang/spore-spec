type Base { pub overload plus { Int.add; Nat.plus; } }
type Child <: Base { pub field flag: Bool; }
static invalid = Child.plus(1, 2);

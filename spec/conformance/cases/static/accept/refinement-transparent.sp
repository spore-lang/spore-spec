type Refined[A, P: A -> Type] { pub field value: A; pub field valid: () -> (P(value)); }
static Positive = Int when self > 0;
static predicate: Int -> Type = value => (value > 0) ~= true;
static explicit: Refined[Int, predicate] = Refined[Int, predicate] { value: 1, valid: () => builtin.refl[Bool, true] };
static short: Positive = explicit;
static named: Int when predicate = explicit;

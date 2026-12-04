type Refined[A, P: A -> Prop] { pub field value: A; pub field valid: () -> (P(value)); }
static Positive = Int when self > 0;
static predicate: Int -> Prop = value => (value > 0) == true;
static explicit: Refined[Int, predicate] = Refined[Int, predicate] { value: 1, valid: () => builtin.path.refl[Bool, true].to_eq() };
static short: Positive = explicit;
static named: Int when predicate = explicit;

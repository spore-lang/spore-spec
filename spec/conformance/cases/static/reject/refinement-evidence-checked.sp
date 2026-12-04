type Refined[A, P: A -> Prop] { pub field value: A; pub field valid: () -> (P(value)); }
static Positive = Int when self > 0;
static wrong: Positive = Positive { value: 0, valid: () => builtin.path.refl[Bool, true].to_eq() };

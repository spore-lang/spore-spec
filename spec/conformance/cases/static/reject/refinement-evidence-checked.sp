type Refined[A, P: A -> Type] { pub field value: A; pub field valid: () -> (P(value)); }
static Positive = Int when self > 0;
static wrong: Positive = Positive { value: 0, valid: () => builtin.refl[Bool, true] };

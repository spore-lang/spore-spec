static Positive = Int when self > 0;
static wrong: Positive = Positive { value: 1, valid: () => builtin.refl[Bool, true] };

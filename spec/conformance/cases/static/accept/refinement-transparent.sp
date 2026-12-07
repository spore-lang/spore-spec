static Positive = Int when self > 0;
static predicate: Int -> Type = x => match x > 0 { Bool.True {} => Unit, _ => Empty };
static explicit: Refined[Int, predicate] = Refined[Int, predicate] { value: 1, valid: () => () };
static short: Positive = explicit;
static named: Int when Bool.True {} = self > 0 = explicit;
static base: Int = short.value;

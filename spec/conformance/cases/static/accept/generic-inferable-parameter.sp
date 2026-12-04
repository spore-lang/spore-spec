fn identity[A: Type](value: A) -> A { value }
static one: Int = identity(1);
static supplied: Int = identity[Int](1);
static inferred_slot: Int = identity[_](1);

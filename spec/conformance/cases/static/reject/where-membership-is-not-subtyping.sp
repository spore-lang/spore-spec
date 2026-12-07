type Mark;
type A where A: Mark;
type Box[T] where T <: Mark;
static bad: Box[A] = Box[A] {};

type Mark;
type A { pub static mark: Mark = Mark {}; }
type Box[T] where T <: Mark;
static bad: Box[A] = Box[A] {};

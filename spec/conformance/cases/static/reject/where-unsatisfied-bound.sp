type Base;
type Other;
type Box[T] where T <: Base { pub field value: T; }
static bad: Box[Other] = Box[Other] { value: Other {} };

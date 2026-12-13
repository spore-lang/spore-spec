type Wrapped { pub field x: Int; from x; }
type NeedsInt[T <: Int];
static invalid = NeedsInt[Wrapped];

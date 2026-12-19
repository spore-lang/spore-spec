type Wrapped { pub field x: Int; refines x; }
type NeedsWrapped[T <: Wrapped];
static invalid = NeedsWrapped[Int];

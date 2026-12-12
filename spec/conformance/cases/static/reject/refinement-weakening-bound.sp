static Byte = Int when (self >= 0, self < 256);
static NonNegative = Int when self >= 0;
fn require_bound[T <: NonNegative](x: T) -> T { x }
fn bad(b: Byte) -> Byte { require_bound[Byte](b) }

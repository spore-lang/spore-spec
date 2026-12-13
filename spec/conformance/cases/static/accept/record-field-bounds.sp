type Reading[A: Type] { pub field raw: A; as super: A = raw; }
type Meter <: Reading[Int];
type NeedsInt[T <: Int];
static checked = NeedsInt[Meter];
type Token {
    pub field code: Int;
    cases { case Item { as super = code; from code; } }
}

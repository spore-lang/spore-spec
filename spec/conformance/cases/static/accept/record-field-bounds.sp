type Reading[A: Type] { pub field raw: A; as super: A = raw; }
type Meter <: Reading[Int];
type NeedsInt[T <: Int];
static checked = NeedsInt[Meter];
type Token {
    pub field code: Int;
    cases { case Item { refines code; } }
}
static item: Token.Item = 7;
static projected = NeedsInt[Token.Item];

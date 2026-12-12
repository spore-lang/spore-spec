type List[A: Type] {
    cases {
        case End;
        case Item { pub field value: A; pub field rest: List[A]; }
    }
}
static NonEmpty = List[Int] when (List[Int].Item { ... } = self);
fn head(xs: NonEmpty) -> Int {
    match xs { List[Int].Item { value: let n, rest: _ } => n }
}

type P;
type Q;
type Family[A: Type] {
    cases {
        Item[T <: P] <: Family[T];
    }
}

static wrong = Family[Q].Item;

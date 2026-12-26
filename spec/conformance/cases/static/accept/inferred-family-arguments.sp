type P;
type Q;
type F[T <: P, x: T] where T <: Q;
type Both where Both <: P, Both <: Q;
type Higher[T: Type@<1>, x: T];
type Family[A: Type] {
    cases {
        Item[T <: P] <: Family[T];
    }
}

static both = F[_, Both {}];
static higher = Higher[_, Int];
static item = Family[Both].Item;

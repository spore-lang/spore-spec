type Monad {
    pub field obj: Type@<0> -> Type@<0>;
    pub field pure: (A: Type@<0>, x: A) -> obj(A);
}
type Option[A: Type@<0>] {
    cases { None; Some { pub field value: A; } }
    pub static monad: Monad = Monad {
        obj: X => Option[X],
        pure: (X, x) => Option[X].Some { value: x }
    };
}
static wrong: Monad = Option[Int];

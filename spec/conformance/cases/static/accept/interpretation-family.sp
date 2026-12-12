type Pointed[F: (X: Type@<0>) -> Type@<0>] {
    pub field pure: [A: Type@<0>] -> A -> F(A);
    as fn: ((X: Type@<0>) -> Type@<0>) = F;
}
fn lift[F: (X: Type@<0>) -> Type@<0>, A: Type@<0>](m: Pointed[F], x: A) -> m(A) {
    m.pure(x)
}

type Box[A: Type@<0>] { pub field value: A; }
static family: (X: Type@<0>) -> Type@<0> = X => Box[X];
static boxes: Pointed[family] = Pointed[family] {
    pure: [A: Type@<0>] => x => Box[A] { value: x }
};
static boxed: Box[Int] = lift(boxes, 42);

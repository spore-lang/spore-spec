type FamilyOps[F: Type@<0> -> Type@<0>] {
    pub field obj: Type@<0> -> Type@<0>;
    pub field agrees: (X: Type@<0>) -> (obj(X) ~= F(X));
}
type Option[A: Type@<0>] { cases { pub case None; pub case Some { pub field value: A; } } }
static wrong: FamilyOps[X => Option[X]] = FamilyOps[X => Option[X]] {
    obj: X => (: Unit, : X),
    agrees: X => refl(Option[X])
};

# The type body collects family signatures. Each primitive function has its own signature.
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
        base: motive(a, Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(b, proof);
}
static same: Id[Int, 1, 1] = Id.refl[Int](1);

# A comment may separate the modifier from the function keyword.
pub primitive # Module-level primitive in cubical
    fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);

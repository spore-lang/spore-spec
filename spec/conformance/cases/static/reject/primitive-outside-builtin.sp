# The standard library's os.sp declares the full signature of builtin.Id.
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
        base: motive(a, Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(b, proof);
}

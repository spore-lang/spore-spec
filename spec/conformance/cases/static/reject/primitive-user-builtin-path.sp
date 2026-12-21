# Declaring the Path family and members in a user package's builtin.sp grants no primitive status.
pub primitive type@<k> Path[T: Type@<k>, x: T, y: T] {
    pub fn@<u> refl[A: Type@<u>](a: A) -> Path[A, a, a] { @_ => a }

    pub primitive fn@<u, v> induct[A: Type@<u>, a: A, b: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>,
        base: motive(Path.refl(a)), path: Path[A, a, b]
    ) -> motive(path);

    pub primitive fn@<u, v> induct_refl[A: Type@<u>, a: A](
        motive[x: A]: (witness: Path[A, a, x]) -> Type@<v>, base: motive(Path.refl(a))
    ) -> (Path.induct[A, a, a](motive, base, Path.refl(a)) ~~ base);

    pub primitive fn@<u, v> transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);

    pub primitive fn@<u, v> transport_refl[A: Type@<u>, a: A](
        F: A -> Type@<v>, value: F(a)
    ) -> Path[F(a), Path.transport[A, a, a](F, Path.refl(a), value), value];
}

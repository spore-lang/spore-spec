# 用户包的 cubical.sp，即使声明相同的族和成员也不取得标准库原语身份。
pub primitive type@<k> Path[T: Type@<k>, x: T, y: T] {
    pub fn@<u> refl[A: Type@<u>](a: A) -> Path[A, a, a] { @_ => a }

    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Path[A, a, x]) -> Type@<v>,
        base: motive(a, Path.refl(a)), path: Path[A, a, b]
    ) -> motive(b, path);

    pub primitive fn@<u, v> inductor_refl[A: Type@<u>, a: A](
        motive: (x: A, witness: Path[A, a, x]) -> Type@<v>, base: motive(a, Path.refl(a))
    ) -> (Path.inductor[A, a, a](motive, base, Path.refl(a)) ~~ base);
}

# builtin 的原语签名节选。
pub primitive # 修饰符和 fn 之间允许注释
    fn@<u, v> transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);
pub primitive fn@<u, v> Path.inductor[A: Type@<u>, a: A, b: A](
    C: (x: A, q: Path[A, a, x]) -> Type@<v>, base: C(a, refl[A, a]), p: Path[A, a, b]
) -> C(b, p);

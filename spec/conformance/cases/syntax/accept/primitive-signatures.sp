# builtin 与 cubical 的原语签名节选。
pub primitive # 修饰符和 fn 之间允许注释
    fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);
pub primitive fn@<u, v> id_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

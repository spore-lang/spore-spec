# 用户包的 builtin.sp，模块路径和签名都与标准库相同。
pub primitive fn@<u, v> id_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

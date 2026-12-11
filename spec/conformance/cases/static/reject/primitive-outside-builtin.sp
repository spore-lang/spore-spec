# 在标准库的 os.sp 中重新声明已登记的原语，签名相同也须拒绝。
pub primitive fn@<u, v> id_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

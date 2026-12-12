# 在标准库的 builtin.sp 中检查登记项的类型注解。
pub primitive static@<u> Id: [A: Type@<u>, a: A, b: A] -> Type@<u>;
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];
pub primitive fn@<u, v> Id.inductor[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> 42;

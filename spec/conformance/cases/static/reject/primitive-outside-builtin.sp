# 在标准库的 os.sp 中重新声明已登记的原语，签名相同也须拒绝。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

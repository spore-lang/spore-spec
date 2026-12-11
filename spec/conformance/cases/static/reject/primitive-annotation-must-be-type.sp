# 在标准库的 builtin.sp 中检查登记项的类型注解。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> 42;

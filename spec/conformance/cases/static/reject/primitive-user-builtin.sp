# 用户包的 builtin.sp，模块路径和签名都与标准库相同。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

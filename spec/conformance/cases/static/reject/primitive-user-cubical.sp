# 用户包的 cubical.sp，模块路径和签名都与标准库相同。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: a ~~ b, value: F(a)
) -> F(b);

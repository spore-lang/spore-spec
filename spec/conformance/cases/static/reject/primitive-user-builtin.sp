# 用户包的 builtin.sp，模块路径和签名都与标准库相同。
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];

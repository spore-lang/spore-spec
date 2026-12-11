# 在标准库的 os.sp 中重新声明已登记的原语，签名相同也须拒绝。
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];

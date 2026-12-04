# 在标准库的 os.sp 中重新声明已登记的原语，签名相同也须拒绝。
pub primitive static@<u> Eq[A: Type@<u>, a: A, b: A]: Prop@<u>;

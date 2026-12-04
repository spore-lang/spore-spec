# builtin.eq 与 builtin.path 的原语签名节选。
pub primitive static@<u> Eq[A: Type@<u>, a: A, b: A]: Prop@<u>;
pub primitive # 修饰符和 fn 之间允许注释
    fn@<u> to_eq[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Eq[A, a, b];

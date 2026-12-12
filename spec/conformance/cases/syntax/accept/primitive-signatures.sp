# 类型正文收集族级签名，函数原语保留单独的签名。
pub primitive type@<k> Id[T: Type@<k>, x: T, y: T] {
    pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Id[A, a, a];

    pub primitive fn@<u, v> inductor[A: Type@<u>, a: A, b: A](
        motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
        base: motive(a, Id.refl(a)), proof: Id[A, a, b]
    ) -> motive(b, proof);
}
static same: Id[Int, 1, 1] = Id.refl[Int](1);

# 修饰符与函数关键字之间允许注释。
pub primitive # cubical 中的模块级原语
    fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
        F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
    ) -> F(b);

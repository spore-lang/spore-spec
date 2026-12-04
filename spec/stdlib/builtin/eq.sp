# 命题相等。形成、反身证明与仅消去到 Prop 的消去器由内核提供。
pub primitive static@<u> Eq[A: Type@<u>, a: A, b: A]: Prop@<u>;

pub primitive fn@<u> refl[A: Type@<u>](a: A) -> Eq[A, a, a];

pub primitive fn@<u, v> recursor[
    A: Type@<u>, a: A, b: A, C: (x: A, e: Eq[A, a, x]) -> Prop@<v>
](base: C(a, refl[A](a)), h: Eq[A, a, b]) -> C(b, h);

pub fn@<u, v> transport[A: Type@<u>, a: A, b: A, P: A -> Prop@<v>](
    h: Eq[A, a, b], pa: P(a)
) -> P(b) {
    recursor@<u, v>[A, a, b, (x, _) => P(x)](pa, h)
}

pub fn@<u> symm[A: Type@<u>, a: A, b: A](h: Eq[A, a, b]) -> Eq[A, b, a] {
    transport[A, a, b, x => Eq[A, x, a]](h, refl[A](a))
}

pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    h: Eq[A, a, b], k: Eq[A, b, c]
) -> Eq[A, a, c] {
    transport[A, b, c, x => Eq[A, a, x]](k, h)
}

pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, h: Eq[A, a, b]
) -> Eq[B, f(a), f(b)] {
    transport@<u, v>[A, a, b, x => Eq[B, f(a), f(x)]](h, refl[B](f(a)))
}

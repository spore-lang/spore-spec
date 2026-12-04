fn@<u, v> by_reflexivity[
    A: Type@<u>, a: A, b: A, C: (x: A, e: builtin.Eq[A, a, x]) -> Prop@<v>
](base: C(a, builtin.eq.refl[A](a)), h: builtin.Eq[A, a, b]) -> C(b, h) {
    builtin.eq.recursor(base, h)
}

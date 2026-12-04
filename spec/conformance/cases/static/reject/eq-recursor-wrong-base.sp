fn@<u, v> wrong_base[A: Type@<u>, a: A, b: A](
    C: (x: A, e: builtin.Eq[A, a, x]) -> Prop@<v>,
    h: builtin.Eq[A, a, b], at_b: C(b, h)
) -> C(b, h) {
    builtin.eq.recursor[A, a, b, C](at_b, h)
}

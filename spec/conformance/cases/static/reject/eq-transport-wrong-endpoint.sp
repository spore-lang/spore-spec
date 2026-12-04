fn@<u, v> wrong_source[A: Type@<u>, a: A, b: A](
    P: A -> Prop@<v>, h: builtin.Eq@<u>[A, a, b], pb: P(b)
) -> P(b) {
    builtin.eq.transport[A, a, b, P](h, pb)
}

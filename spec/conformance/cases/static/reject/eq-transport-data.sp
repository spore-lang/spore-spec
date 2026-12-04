fn@<u, v> cast_data[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, h: builtin.Eq@<u>[A, a, b], value: F(a)
) -> F(b) {
    builtin.eq.transport[A, a, b, F](h, value)
}

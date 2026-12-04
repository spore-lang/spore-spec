fn@<u> to_path[A: Type@<u>, a: A, b: A](h: builtin.Eq[A, a, b]) -> builtin.Path[A, a, b] {
    builtin.eq.recursor[A, a, b, (x, _) => builtin.Path[A, a, x]](builtin.path.refl[A, a], h)
}

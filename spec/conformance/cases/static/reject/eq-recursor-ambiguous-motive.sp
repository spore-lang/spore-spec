fn@<u> ambiguous_motive[A: Type@<u>, a: A, b: A](h: builtin.Eq[A, a, b]) -> A {
    let proof = builtin.eq.recursor(builtin.eq.refl[A](a), h);
    a
}

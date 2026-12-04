fn to_eq[A: Type](value: A) -> A { value }
fn@<u> wrong[A: Type@<u>, a: A, b: A](h: builtin.Eq[A, a, b]) -> builtin.Eq[A, a, b] {
    h.to_eq()
}

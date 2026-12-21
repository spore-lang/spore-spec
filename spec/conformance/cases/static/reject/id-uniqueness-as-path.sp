fn@<u> wrong[A: Type@<u>, a: A, b: A](
    h: Id.is_set(A), p: a ~~ b, q: a ~~ b
) -> (p ~~ q) {
    Path.by_uniqueness[A, a, b](h, p, q)
}

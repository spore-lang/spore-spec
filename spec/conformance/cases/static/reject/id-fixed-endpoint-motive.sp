fn@<u, v> wrong[A: Type@<u>, a: A](
    C: (q: a ~= a) -> Type@<v>, d: C(refl[A, a]), p: a ~= a
) -> C(p) {
    id_induction[A, a, a]((x, q) => C(q), d, p)
}

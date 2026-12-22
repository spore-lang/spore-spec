fn@<u, v> wrong[A: Type@<u>, a: A](
    C: (q: a ~= a) -> Type@<v>, d: C(refl(a)), p: a ~= a
) -> C(p) {
    Id.induct[A, a, a]([x] => q => C(q), d, p)
}

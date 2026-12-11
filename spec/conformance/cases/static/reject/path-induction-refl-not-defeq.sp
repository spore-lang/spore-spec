fn@<u, v> wrong[A: Type@<u>, a: A](
    C: (x: A, q: a ~~ x) -> Type@<v>, d: C(a, path_refl[A, a])
) -> (path_induction[A, a, a](C, d, path_refl[A, a]) ~~ d) {
    path_refl[C(a, path_refl[A, a]), d]
}

fn@<u, v> wrong[A: Type@<u>, a: A](
    C[x: A]: (q: a ~~ x) -> Type@<v>, d: C(Path.refl(a))
) -> (Path.inductor[A, a, a](C, d, Path.refl(a)) ~~ d) {
    Path.refl(d)
}

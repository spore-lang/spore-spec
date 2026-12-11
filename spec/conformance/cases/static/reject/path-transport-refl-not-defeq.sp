fn@<u, v> wrong[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    path_transport[A, a, a](F, path_refl[A, a], x) ~~ x
) { path_refl[F(a), x] }

fn@<u, v> wrong[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    path_transport[A, a, a](F, Path.refl(a), x) ~~ x
) { Path.refl(x) }

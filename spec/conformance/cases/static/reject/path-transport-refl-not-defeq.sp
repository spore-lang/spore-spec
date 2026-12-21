fn@<u, v> wrong[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    Path.transport[A, a, a](F, Path.refl(a), x) ~~ x
) { Path.refl(x) }

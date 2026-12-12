import cubical;

fn@<u, v> wrong[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    cubical.path_transport[A, a, a](F, cubical.path_refl[A, a], x) ~~ x
) { cubical.path_refl[F(a), x] }

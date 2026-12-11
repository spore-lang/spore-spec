import cubical;

fn@<u, v> wrong[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    cubical.path_transport[A, a, a](F, cubical.Path.refl(a), x) ~~ x
) { cubical.Path.refl(x) }

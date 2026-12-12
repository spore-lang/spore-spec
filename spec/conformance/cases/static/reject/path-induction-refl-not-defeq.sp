import cubical;

fn@<u, v> wrong[A: Type@<u>, a: A](
    C: (x: A, q: a ~~ x) -> Type@<v>, d: C(a, cubical.Path.refl(a))
) -> (cubical.Path.inductor[A, a, a](C, d, cubical.Path.refl(a)) ~~ d) {
    cubical.Path.refl(d)
}

import cubical;

fn@<u, v> wrong[A: Type@<u>, a: A](
    C: (x: A, q: a ~~ x) -> Type@<v>, d: C(a, cubical.path_refl[A, a])
) -> (cubical.path_induction[A, a, a](C, d, cubical.path_refl[A, a]) ~~ d) {
    cubical.path_refl[C(a, cubical.path_refl[A, a]), d]
}

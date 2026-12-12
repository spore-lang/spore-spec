import cubical;

fn@<u, v> cubical_id_beta[A: Type@<u>, a: A](
    C: (x: A, q: cubical.Id[A, a, x]) -> Type@<v>, d: C(a, cubical.refl(a))
) -> cubical.Id[C(a, cubical.refl(a)), cubical.Id.inductor(C, d, cubical.refl(a)), d] {
    cubical.refl(d)
}

fn@<u> constant_image[A: Type@<u>](x: A) -> cubical.Id[
    cubical.Path[A, x, x], cubical.id_to_path(cubical.refl(x)), cubical.Path.refl(x)
] { cubical.refl(cubical.Path.refl(x)) }

fn@<u> id_roundtrip[A: Type@<u>, a: A, b: A](p: cubical.Id[A, a, b]) -> (
    cubical.path_to_id(cubical.id_to_path(p)) ~~ p
) {
    cubical.Id.inductor[A, a, b](
        (x, q) => cubical.path_to_id[A, a, x](cubical.id_to_path[A, a, x](q)) ~~ q,
        cubical.path_transport_refl[A, a](x => cubical.Id[A, a, x], cubical.refl(a)),
        p
    )
}

fn@<u> path_roundtrip[A: Type@<u>, a: A, b: A](p: a ~~ b) -> (
    cubical.id_to_path(cubical.path_to_id(p)) ~~ p
) {
    cubical.Path.inductor[A, a, b](
        (x, q) => cubical.id_to_path[A, a, x](cubical.path_to_id[A, a, x](q)) ~~ q,
        cubical.path_congr_arg(
            (q: cubical.Id[A, a, a]) => cubical.id_to_path[A, a, a](q),
            id_roundtrip[A, a, a](cubical.refl(a))
        ),
        p
    )
}

fn@<u, v> funext_theorem[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> cubical.Id[B(x), f(x), g(x)]) -> cubical.Id[(x: A) -> B(x), f, g] {
    cubical.funext[A, B, f, g](h)
}

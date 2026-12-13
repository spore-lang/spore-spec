fn@<u, v> id_beta[A: Type@<u>, a: A](
    C[x: A]: (q: Id[A, a, x]) -> Type@<v>, d: C(refl(a))
) -> Id[C(refl(a)), Id.inductor(C, d, refl(a)), d] {
    refl(d)
}

fn@<u> constant_image[A: Type@<u>](x: A) -> (id_to_path(refl(x)) ~= Path.refl(x)) {
    refl(Path.refl(x))
}

fn@<u> id_roundtrip[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> (
    path_to_id(id_to_path(p)) ~~ p
) {
    Id.inductor[A, a, b](
        [x] => q => path_to_id[A, a, x](id_to_path[A, a, x](q)) ~~ q,
        path_transport_refl[A, a](x => Id[A, a, x], refl(a)),
        p
    )
}

fn@<u> path_roundtrip[A: Type@<u>, a: A, b: A](p: a ~~ b) -> (
    id_to_path(path_to_id(p)) ~~ p
) {
    Path.inductor[A, a, b](
        [x] => q => id_to_path[A, a, x](path_to_id[A, a, x](q)) ~~ q,
        path_congr_arg(
            (q: Id[A, a, a]) => id_to_path[A, a, a](q),
            id_roundtrip[A, a, a](refl(a))
        ),
        p
    )
}

fn@<u, v> funext_theorem[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> Id[B(x), f(x), g(x)]) -> Id[(x: A) -> B(x), f, g] {
    funext[A, B, f, g](h)
}

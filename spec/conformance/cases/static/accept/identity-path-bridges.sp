fn@<u, v> id_beta[A: Type@<u>, a: A](
    C[x: A]: (q: Id[A, a, x]) -> Type@<v>, d: C(refl(a))
) -> Id[C(refl(a)), Id.induct(C, d, refl(a)), d] {
    refl(d)
}

fn@<u> constant_image[A: Type@<u>](x: A) -> (Id.to_path(refl(x)) ~= Path.refl(x)) {
    refl(Path.refl(x))
}

fn@<u> id_roundtrip[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> (
    Path.to_id(Id.to_path(p)) ~~ p
) {
    Id.induct[A, a, b](
        [x] => q => Path.to_id[A, a, x](Id.to_path[A, a, x](q)) ~~ q,
        Path.transport_refl[A, a](x => Id[A, a, x], refl(a)),
        p
    )
}

fn@<u> path_roundtrip[A: Type@<u>, a: A, b: A](p: a ~~ b) -> (
    Id.to_path(Path.to_id(p)) ~~ p
) {
    Path.induct[A, a, b](
        [x] => q => Id.to_path[A, a, x](Path.to_id[A, a, x](q)) ~~ q,
        Path.map(
            (q: Id[A, a, a]) => Id.to_path[A, a, a](q),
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

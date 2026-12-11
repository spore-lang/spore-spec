fn@<u> constant_image[A: Type@<u>](x: A) -> (
    id_to_path(refl[A, x]) ~= path_refl[A, x]
) { refl }

fn@<u> id_roundtrip[A: Type@<u>, a: A, b: A](p: a ~= b) -> (
    path_to_id(id_to_path(p)) ~~ p
) {
    id_induction[A, a, b](
        (x, q) => path_to_id[A, a, x](id_to_path[A, a, x](q)) ~~ q,
        path_transport_refl[A, a](x => a ~= x, refl[A, a]),
        p
    )
}

fn@<u> path_roundtrip[A: Type@<u>, a: A, b: A](p: a ~~ b) -> (
    id_to_path(path_to_id(p)) ~~ p
) {
    path_induction[A, a, b](
        (x, q) => id_to_path[A, a, x](path_to_id[A, a, x](q)) ~~ q,
        path_congr_arg((q: a ~= a) => id_to_path[A, a, a](q), id_roundtrip[A, a, a](refl[A, a])),
        p
    )
}

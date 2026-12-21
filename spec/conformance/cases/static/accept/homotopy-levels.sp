fn@<u> contract[A: Type@<u>](h: is_contr(A), x: A) -> (h.0 ~~ x) {
    h.1(x)
}

fn@<u> prop_from_center[A: Type@<u>](h: is_contr(A)) -> is_prop(A) {
    (x, y) => Path.compose(Path.reverse(h.1(x)), h.1(y))
}

fn@<u> paths[A: Type@<u>](h: is_set(A), a: A, b: A) -> is_prop(a ~~ b) {
    h[a, b]
}

fn@<u> proofs[A: Type@<u>](h: Id.is_set(A), a: A, b: A) -> Id.is_prop(a ~= b) {
    h[a, b]
}

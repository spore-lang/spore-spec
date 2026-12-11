import cubical;
import cubical.Path;

fn@<u> reverse[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    cubical.path_symm[A, a, b](p)
}

fn@<u> paths_equal[A: Type@<u>, a: A, b: A](
    unique_a: cubical.UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> (p ~~ q) {
    cubical.path_squash[A, a, b](unique_a, p, q)
}

fn@<u, v> extensional[A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)](
    h: (x: A) -> (f(x) ~~ g(x))
) -> (f ~~ g) {
    cubical.function_path_from_pointwise[A, B, f, g](h)
}

fn@<u, v> carry[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b) {
    cubical.path_transport[A, a, b](F, p, value)
}

fn@<u, v> transport_at_constant[A: Type@<u>, a: A](F: A -> Type@<v>, x: F(a)) -> (
    cubical.path_transport[A, a, a](F, cubical.path_refl[A, a], x) ~~ x
) { cubical.path_transport_refl[A, a](F, x) }

fn@<u, v> induction_at_constant[A: Type@<u>, a: A](
    C: (x: A, q: a ~~ x) -> Type@<v>, d: C(a, cubical.path_refl[A, a])
) -> (cubical.path_induction[A, a, a](C, d, cubical.path_refl[A, a]) ~~ d) {
    cubical.path_induction_refl[A, a](C, d)
}

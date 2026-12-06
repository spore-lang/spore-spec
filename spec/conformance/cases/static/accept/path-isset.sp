import builtin;
import builtin.Path;

fn@<u> reverse[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    builtin.symm[A, a, b](p)
}

fn@<u> paths_equal[A: Type@<u>, a: A, b: A](
    unique_a: builtin.UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> (p ~= q) {
    builtin.squash[A, a, b](unique_a, p, q)
}

fn@<u, v> extensional[A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)](
    h: (x: A) -> (f(x) ~= g(x))
) -> (f ~= g) {
    builtin.funext[A, B, f, g](h)
}

fn@<u, v> carry[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b) {
    builtin.transport[A, a, b](F, p, value)
}

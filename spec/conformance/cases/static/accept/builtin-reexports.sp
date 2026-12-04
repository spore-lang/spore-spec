import builtin.eq;
import builtin.path;
import builtin.Eq;
import builtin.Path;

static constant_path: Path[Int, 1, 1] = path.refl[Int, 1];
static reflexive_proof: Eq[Int, 1, 1] = eq.refl(1);

fn@<u> finish_proof[A: Type@<u>, a: A, b: A, c: A](
    h: eq.Eq[A, a, b], p: Path[A, b, c]
) -> Eq[A, a, c] {
    eq.compose(h, p.to_eq())
}

fn@<u> join_paths[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: path.Path[A, b, c]
) -> builtin.Path[A, a, c] {
    path.compose(p, q)
}

fn@<u, v> carry_value[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b) {
    path.transport(F, p, value)
}

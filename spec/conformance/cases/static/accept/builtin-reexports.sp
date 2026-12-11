import builtin;
import cubical;
pub import builtin.Id;
pub import builtin.refl;
pub import builtin.funext;
pub import cubical.Path;
pub import cubical.path_refl;

static same: Id[Int, 1, 1] = refl[Int, 1];
static constant_path: Path[Int, 1, 1] = path_refl[Int, 1];

fn@<u> join_ids[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: builtin.Id[A, b, c]
) -> builtin.Id[A, a, c] {
    builtin.compose(p, q)
}

fn@<u, v> extensional_id[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> Id[B(x), f(x), g(x)]) -> builtin.Id[(x: A) -> B(x), f, g] {
    funext(h)
}

fn@<u> join_paths[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: cubical.Path[A, b, c]
) -> cubical.Path[A, a, c] {
    cubical.path_compose(p, q)
}

fn@<u> merge_paths[A: Type@<u>, a: A, b: A](
    unique_a: cubical.UniquePath[A], p: Path[A, a, b], q: cubical.Path[A, a, b]
) -> (p ~~ q) {
    cubical.path_squash(unique_a, p, q)
}

fn@<u> reverse_path[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> cubical.Path[A, b, a] {
    cubical.path_symm(p)
}

fn@<u, v> carry_value[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b) {
    cubical.path_transport(F, p, value)
}

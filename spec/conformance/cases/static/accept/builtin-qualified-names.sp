import builtin;

static same_function: refl[Int] ~= builtin.Id.refl[Int] = builtin.refl(Id.refl[Int]);
static higher: Int ~= Int = builtin.refl(Int);
static same: Id[Int, 1, 1] = refl[Int](1);
static constant_path: Path[Int, 1, 1] = Path.refl(1);

fn@<u> join_ids[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: builtin.Id[A, b, c]
) -> builtin.Id[A, a, c] {
    builtin.Id.compose(p, q)
}

fn@<u, v> extensional_id[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> Id[B(x), f(x), g(x)]) -> builtin.Id[(x: A) -> B(x), f, g] {
    builtin.funext(h)
}

fn@<u> join_paths[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: builtin.Path[A, b, c]
) -> builtin.Path[A, a, c] {
    builtin.Path.compose(p, q)
}

fn@<u> merge_paths[A: Type@<u>, a: A, b: A](
    unique_a: builtin.is_set(A), p: Path[A, a, b], q: builtin.Path[A, a, b]
) -> (p ~~ q) {
    builtin.Path.by_uniqueness(unique_a, p, q)
}

fn@<u> reverse_path[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> builtin.Path[A, b, a] {
    builtin.Path.reverse(p)
}

fn@<u, v> carry_value[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b) {
    builtin.Path.transport(F, p, value)
}

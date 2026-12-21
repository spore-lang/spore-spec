static witness = refl(1);
static same: Id[Int, 1, 1] = witness;
static constant: Path[Int, 1, 1] = Path.refl(1);
static path: (1 ~~ 1) = Id.to_path(same);
static proof: (1 ~= 1) = Path.to_id(path);
static flag: Bool = true;
static zero: Nat = Nat.Zero {};
static unit_value: Unit = ();

fn@<u> reverse_id[A: Type@<u>, a: A, b: A](p: Id[A, a, b]) -> Id[A, b, a] {
    Id.reverse(p)
}

fn@<u> join_ids[A: Type@<u>, a: A, b: A, c: A](
    p: Id[A, a, b], q: Id[A, b, c]
) -> Id[A, a, c] {
    Id.compose(p, q)
}

fn@<u> merge_ids[A: Type@<u>, a: A, b: A](
    unique_a: Id.is_set(A), p: a ~= b, q: a ~= b
) -> (p ~= q) {
    Id.by_uniqueness(unique_a, p, q)
}

fn@<u, v> extensional[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> (f(x) ~= g(x))) -> (f ~= g) {
    funext(h)
}

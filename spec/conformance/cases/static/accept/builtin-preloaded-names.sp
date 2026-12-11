static same: Id[Int, 1, 1] = refl[Int, 1];
static constant_path: Path[Int, 1, 1] = path_refl[Int, 1];
static flag: Bool = true;
static zero: Nat = Nat.Zero {};
static unit_value: Unit = ();

fn@<u> reverse_path[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    path_symm(p)
}

fn@<u> join_paths[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    path_compose(p, q)
}

fn@<u> merge_paths[A: Type@<u>, a: A, b: A](
    unique_a: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> (p ~~ q) {
    squash(unique_a, p, q)
}

import builtin;

fn@<u, v> apply_pi[A: Type@<u>, B: A -> Type@<v>](f: (x: A) -> B(x), a: A) -> B(a) { f(a) }

fn@<u, v> rebuild_pair[A: Type@<u>, B: A -> Type@<v>](
    s: (x: A, : B(x))
) -> builtin.Path[(x: A, : B(x)), (s.0, s.1), s] {
    builtin.refl[(x: A, : B(x)), s]
}

fn@<v> from_empty[C: builtin.Empty -> Type@<v>](e: builtin.Empty) -> C(e) {
    builtin.Empty.inductor(C, e)
}

static one: builtin.Nat = builtin.Nat.Succ { previous: builtin.Nat.Zero {} };
static rebuilt: builtin.Nat = builtin.Nat.inductor(
    n => builtin.Nat, builtin.Nat.Zero {}, (n, k) => builtin.Nat.Succ { previous: k }, one
);
static succ_beta: builtin.Path[builtin.Nat, rebuilt, one] = builtin.refl[builtin.Nat, one];

fn@<u, v> apply_path_inductor[A: Type@<u>, a: A, b: A](
    C: (x: A, q: builtin.Path[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl[A, a]), p: builtin.Path[A, a, b]
) -> C(b, p) { builtin.Path.inductor(C, base, p) }

fn@<u, v> path_inductor_at_refl[A: Type@<u>, a: A](
    C: (x: A, q: builtin.Path[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl[A, a])
) -> builtin.Path[C(a, builtin.refl[A, a]), builtin.Path.inductor[A, a, a](C, base, builtin.refl[A, a]), base] {
    builtin.Path.inductor_refl[A, a](C, base)
}

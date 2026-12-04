fn@<u, v> apply_pi[A: Type@<u>, B: A -> Type@<v>](f: builtin.Pi[A, B], a: A) -> B(a) { f(a) }

fn@<u, v> rebuild_pair[A: Type@<u>, B: A -> Type@<v>](
    s: builtin.Sigma[A, B]
) -> builtin.Path[builtin.Sigma[A, B], (s.0, s.1), s] {
    builtin.path.refl[builtin.Sigma[A, B], s]
}

fn@<v> from_empty[C: builtin.Empty -> Type@<v>](e: builtin.Empty) -> C(e) {
    builtin.Empty.ind(C, e)
}

static one: builtin.Nat = builtin.Nat.Succ { previous: builtin.Nat.Zero {} };
static rebuilt: builtin.Nat = builtin.Nat.ind(
    n => builtin.Nat, builtin.Nat.Zero {}, (n, k) => builtin.Nat.Succ { previous: k }, one
);
static succ_beta: builtin.Path[builtin.Nat, rebuilt, one] = builtin.path.refl[builtin.Nat, one];

fn@<u, v> path_induction[A: Type@<u>, a: A, b: A](
    C: (x: A, q: builtin.Path[A, a, x]) -> Type@<v>,
    base: C(a, builtin.path.refl[A, a]), p: builtin.Path[A, a, b]
) -> C(b, p) { builtin.path.J(C, base, p) }

fn@<u, v> path_induction_at_refl[A: Type@<u>, a: A](
    C: (x: A, q: builtin.Path[A, a, x]) -> Type@<v>,
    base: C(a, builtin.path.refl[A, a])
) -> builtin.Path[C(a, builtin.path.refl[A, a]), builtin.path.J[A, a, a](C, base, builtin.path.refl[A, a]), base] {
    builtin.path.J_refl[A, a](C, base)
}

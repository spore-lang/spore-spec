import builtin;

fn@<u, v> apply_pi[A: Type@<u>, B: A -> Type@<v>](f: (x: A) -> B(x), a: A) -> B(a) { f(a) }

fn@<u, v> rebuild_pair[A: Type@<u>, B: A -> Type@<v>](
    s: (x: A, : B(x))
) -> builtin.Id[(x: A, : B(x)), (s.0, s.1), s] {
    builtin.refl[(x: A, : B(x)), s]
}

fn@<v> from_empty[C: builtin.Empty -> Type@<v>](e: builtin.Empty) -> C(e) {
    builtin.Empty.ind(C, e)
}

static one: builtin.Nat = builtin.Nat.Succ { previous: builtin.Nat.Zero {} };
static rebuilt: builtin.Nat = builtin.Nat.ind(
    n => builtin.Nat, builtin.Nat.Zero {}, (n, k) => builtin.Nat.Succ { previous: k }, one
);
static succ_beta: builtin.Id[builtin.Nat, rebuilt, one] = builtin.refl[builtin.Nat, one];

fn@<u, v> apply_id_induction[A: Type@<u>, a: A, b: A](
    C: (x: A, q: builtin.Id[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl[A, a]), p: builtin.Id[A, a, b]
) -> C(b, p) { builtin.id_induction(C, base, p) }

fn@<u, v> id_induction_at_refl[A: Type@<u>, a: A](
    C: (x: A, q: builtin.Id[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl[A, a])
) -> builtin.Id[C(a, builtin.refl[A, a]), builtin.id_induction[A, a, a](C, base, builtin.refl[A, a]), base] {
    builtin.refl[C(a, builtin.refl[A, a]), base]
}

fn@<u, v> transport_at_refl[A: Type@<u>, a: A](F: A -> Type@<v>, v: F(a)) -> (
    builtin.transport[A, a, a](F, builtin.refl[A, a], v) ~= v
) { builtin.refl[F(a), v] }

fn@<u> squash_ids[A: Type@<u>, a: A, b: A](
    unique_a: builtin.UniqueId[A], p: a ~= b, q: a ~= b
) -> (p ~= q) {
    builtin.squash[A, a, b](unique_a, p, q)
}

fn@<u, v> extensional_id[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](h: (x: A) -> (f(x) ~= g(x))) -> (f ~= g) {
    builtin.funext[A, B, f, g](h)
}

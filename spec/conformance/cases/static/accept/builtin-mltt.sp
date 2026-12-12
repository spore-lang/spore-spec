import builtin;

fn@<u, v> apply_pi[A: Type@<u>, B: A -> Type@<v>](f: (x: A) -> B(x), a: A) -> B(a) { f(a) }

fn@<u, v> rebuild_pair[A: Type@<u>, B: A -> Type@<v>](
    s: (x: A, : B(x))
) -> builtin.Id[(x: A, : B(x)), (s.0, s.1), s] {
    builtin.Id.refl[(x: A, : B(x))](s)
}

fn@<v> from_empty[C: builtin.Empty -> Type@<v>](e: builtin.Empty) -> C(e) {
    builtin.Empty.inductor(C, e)
}

fn@<u, v> fold_list[A: Type@<u>, B: Type@<v>](
    empty: B, item: (A, B) -> B, xs: builtin.List[A]
) -> B {
    builtin.List.inductor@<u, v>[A](_ => B, empty, (x, tail, result) => item(x, result), xs)
}

static one: builtin.Nat = builtin.Nat.Succ { previous: builtin.Nat.Zero {} };
static rebuilt: builtin.Nat = builtin.Nat.inductor(
    n => builtin.Nat, builtin.Nat.Zero {}, (n, k) => builtin.Nat.Succ { previous: k }, one
);
static succ_beta: builtin.Id[builtin.Nat, rebuilt, one] = builtin.refl(one);

fn@<k> identity_type[T: Type@<k>](x: T, y: T) -> Type@<k> { Id[T, x, y] }

fn@<u, v> apply_id_inductor[A: Type@<u>, a: A, b: A](
    C: (x: A, q: builtin.Id[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl(a)), p: builtin.Id[A, a, b]
) -> C(b, p) { builtin.Id.inductor(C, base, p) }

fn@<u, v> id_inductor_at_refl[A: Type@<u>, a: A](
    C: (x: A, q: builtin.Id[A, a, x]) -> Type@<v>,
    base: C(a, builtin.refl(a))
) -> builtin.Id[C(a, builtin.refl(a)), builtin.Id.inductor[A, a, a](C, base, builtin.refl(a)), base] {
    refl(base)
}

fn@<u, v> transport_at_refl[A: Type@<u>, a: A](F: A -> Type@<v>, v: F(a)) -> (
    builtin.transport[A, a, a](F, builtin.refl(a), v) ~= v
) { builtin.refl(v) }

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

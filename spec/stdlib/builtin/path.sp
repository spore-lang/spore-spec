import builtin.eq.Eq;

pub static@<u> Path[A: Type@<u>, a: A, b: A]: Type@<u> =
    @i -> A@[i = 0 => a, i = 1 => b];

pub static@<u> refl[A: Type@<u>, a: A]: Path[A, a, a] = @_ => a;

pub primitive fn@<u> to_eq[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Eq[A, a, b];

pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    @i => p@(~i)
}

pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

# 这两项是待选 Kan 规则须实现的契约。
pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

pub fn@<u, v> transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), transport[A, a, a](F, refl[A, a], value), value];

pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    transport[A, b, c](x => Path[A, a, x], q, p)
}

pub fn@<u, v> J[A: Type@<u>, a: A, b: A](
    C: (x: A, q: Path[A, a, x]) -> Type@<v>, base: C(a, refl[A, a]), p: Path[A, a, b]
) -> C(b, p) {
    let S = (x: A, : Path[A, a, x]);
    let start: S = (a, refl[A, a]);
    let end: S = (b, p);
    let contraction: Path[S, start, end] = @i => (p@i, @j => p@(i & j));
    transport[S, start, end](s => C(s.0, s.1), contraction, base)
}

pub fn@<u, v> J_refl[A: Type@<u>, a: A](
    C: (x: A, q: Path[A, a, x]) -> Type@<v>, base: C(a, refl[A, a])
) -> Path[C(a, refl[A, a]), J[A, a, a](C, base, refl[A, a]), base] {
    let S = (x: A, : Path[A, a, x]);
    transport_refl[S, (a, refl[A, a])](s => C(s.0, s.1), base)
}

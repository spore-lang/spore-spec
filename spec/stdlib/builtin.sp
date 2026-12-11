pub static Unit: Type@<0> = (:);

pub fn@<v> Unit.ind(C: Unit -> Type@<v>, at_unit: C(()), x: Unit) -> C(x) {
    at_unit
}

pub type Empty { cases {} }

pub fn@<v> Empty.ind(C: Empty -> Type@<v>, x: Empty) -> C(x) {
    match x {}
}

pub type@<u, v> Refined[A: Type@<u>, P: A -> Type@<v>] {
    pub field value: A;
    pub field valid: P(value);
}

pub type@<u, v> Either[A: Type@<u>, B: Type@<v>] {
    cases {
        pub case Left { pub field value: A; }
        pub case Right { pub field value: B; }
    }
}

pub fn@<u, v, w> Either.ind[A: Type@<u>, B: Type@<v>](
    C: Either[A, B] -> Type@<w>,
    at_left: (x: A) -> C(Either[A, B].Left { value: x }),
    at_right: (y: B) -> C(Either[A, B].Right { value: y }),
    s: Either[A, B]
) -> C(s) {
    match s {
        Either[A, B].Left { value: let x } => at_left(x),
        Either[A, B].Right { value: let y } => at_right(y)
    }
}

pub type Bool {
    cases { pub case False; pub case True; }
    match Bool.True {};
}
pub static false: Bool = Bool.False {};
pub static true: Bool = Bool.True {};

pub fn@<v> Bool.ind(C: Bool -> Type@<v>, at_false: C(false), at_true: C(true), b: Bool) -> C(b) {
    match b { Bool.False {} => at_false, Bool.True {} => at_true }
}

pub type Nat {
    cases {
        pub case Zero;
        pub case Succ { pub field previous: Nat; }
    }
}

pub fn@<v> Nat.ind(
    C: Nat -> Type@<v>, zero: C(Nat.Zero {}),
    step: (n: Nat, ih: C(n)) -> C(Nat.Succ { previous: n }), n: Nat
) -> C(n) {
    match n {
        Nat.Zero {} => zero,
        Nat.Succ { previous: let k } => step(k, Nat.ind(C, zero, step, k))
    }
}

pub type@<u> List[A: Type@<u>] {
    cases {
        pub case Empty;
        pub case Item { pub field value: A; pub field rest: List[A]; }
    }
}

pub fn@<u, v> List.ind[A: Type@<u>](
    C: List[A] -> Type@<v>, empty: C(List[A].Empty {}),
    item: (x: A, tail: List[A], ih: C(tail)) -> C(List[A].Item { value: x, rest: tail }),
    xs: List[A]
) -> C(xs) {
    match xs {
        List[A].Empty {} => empty,
        List[A].Item { value: let x, rest: let tail } =>
            item(x, tail, List.ind[A](C, empty, item, tail))
    }
}

pub type@<u, v> W[A: Type@<u>, B: A -> Type@<v>] {
    cases {
        pub case Sup {
            pub field label: A;
            pub field children: B(label) -> W[A, B];
        }
    }
}

pub fn@<u, v, w> W.ind[A: Type@<u>, B: A -> Type@<v>](
    C: W[A, B] -> Type@<w>,
    step: (label: A, children: B(label) -> W[A, B], ih: (i: B(label)) -> C(children(i)))
        -> C(W[A, B].Sup { label: label, children: children }),
    tree: W[A, B]
) -> C(tree) {
    match tree {
        W[A, B].Sup { label: let a, children: let branches } =>
            step(a, branches, i => W.ind[A, B](C, step, branches(i)))
    }
}

# 第一阶段的同一类型
pub primitive static@<u> Id: [A: Type@<u>, a: A, b: A] -> Type@<u>;
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];
pub primitive fn@<u, v> id_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    id_induction[A, a, b]((x, _) => F(x), value, p)
}

pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: a ~= b) -> (b ~= a) {
    transport[A, a, b](x => x ~= a, p, refl[A, a])
}

pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](p: a ~= b, q: b ~= c) -> (a ~= c) {
    transport[A, b, c](x => a ~= x, q, p)
}

pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: a ~= b
) -> (f(a) ~= f(b)) {
    transport[A, a, b](x => f(a) ~= f(x), p, refl[B, f(a)])
}

pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> (a ~= b);

# 第二阶段的立方路径
pub static@<u> Path: [A: Type@<u>, a: A, b: A] -> Type@<u> =
    [A, a, b] => @i -> A@[i = 0 => a, i = 1 => b];

pub static@<u> path_refl: [A: Type@<u>, a: A] -> Path[A, a, a] =
    [A, a] => @_ => a;

pub static@<u> UniquePath: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> (p: a ~~ b, q: a ~~ b) -> (p ~~ q);

pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> Path[Path[A, a, b], p, q] {
    unique(a, b)(p, q)
}

# 维度没有对径。反转是把常值路径沿 p 运到另一端。
pub fn@<u> path_symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    path_transport[A, a, b](x => Path[A, x, a], p, path_refl[A, a])
}

pub fn@<u, v> path_congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

pub fn@<u, v> function_path_from_pointwise[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> Path[B(x), f(x), g(x)]) -> Path[(x: A) -> B(x), f, g] {
    @i => (x: A) => pointwise(x)@i
}

# Kan 运输与路径归纳各自给出反身情形的见证。
pub primitive fn@<u, v> path_transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

pub primitive fn@<u, v> path_transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), path_transport[A, a, a](F, path_refl[A, a], value), value];

pub fn@<u> path_compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    path_transport[A, b, c](x => Path[A, a, x], q, p)
}

pub primitive fn@<u, v> path_induction[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Path[A, a, x]) -> Type@<v>,
    base: motive(a, path_refl[A, a]), path: Path[A, a, b]
) -> motive(b, path);

pub primitive fn@<u, v> path_induction_refl[A: Type@<u>, a: A](
    motive: (x: A, witness: Path[A, a, x]) -> Type@<v>, base: motive(a, path_refl[A, a])
) -> (path_induction[A, a, a](motive, base, path_refl[A, a]) ~~ base);

pub fn@<u> id_to_path[A: Type@<u>, a: A, b: A](p: a ~= b) -> (a ~~ b) {
    transport[A, a, b](x => a ~~ x, p, path_refl[A, a])
}

pub fn@<u> path_to_id[A: Type@<u>, a: A, b: A](p: a ~~ b) -> (a ~= b) {
    path_transport[A, a, b](x => a ~= x, p, refl[A, a])
}

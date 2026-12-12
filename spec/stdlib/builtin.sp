pub static Unit: Type@<0> = (:);

pub fn@<v> Unit.inductor(C: Unit -> Type@<v>, at_unit: C(()), x: Unit) -> C(x) {
    at_unit
}

pub type Empty { cases {} }

pub fn@<v> Empty.inductor(C: Empty -> Type@<v>, x: Empty) -> C(x) {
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

pub fn@<u, v, w> Either.inductor[A: Type@<u>, B: Type@<v>](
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

pub fn@<v> Bool.inductor(C: Bool -> Type@<v>, at_false: C(false), at_true: C(true), b: Bool) -> C(b) {
    match b { Bool.False {} => at_false, Bool.True {} => at_true }
}

pub type Nat {
    cases {
        pub case Zero;
        pub case Succ { pub field previous: Nat; }
    }
}

pub fn@<v> Nat.inductor(
    C: Nat -> Type@<v>, zero: C(Nat.Zero {}),
    step: (n: Nat, ih: C(n)) -> C(Nat.Succ { previous: n }), n: Nat
) -> C(n) {
    match n {
        Nat.Zero {} => zero,
        Nat.Succ { previous: let k } => step(k, Nat.inductor(C, zero, step, k))
    }
}

pub type@<u> List[A: Type@<u>] {
    cases {
        pub case Empty;
        pub case Item { pub field value: A; pub field rest: List[A]; }
    }
}

pub fn@<u, v> List.inductor[A: Type@<u>](
    C: List[A] -> Type@<v>, empty: C(List[A].Empty {}),
    item: (x: A, tail: List[A], ih: C(tail)) -> C(List[A].Item { value: x, rest: tail }),
    xs: List[A]
) -> C(xs) {
    match xs {
        List[A].Empty {} => empty,
        List[A].Item { value: let x, rest: let tail } =>
            item(x, tail, List.inductor[A](C, empty, item, tail))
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

pub fn@<u, v, w> W.inductor[A: Type@<u>, B: A -> Type@<v>](
    C: W[A, B] -> Type@<w>,
    step: (label: A, children: B(label) -> W[A, B], ih: (i: B(label)) -> C(children(i)))
        -> C(W[A, B].Sup { label: label, children: children }),
    tree: W[A, B]
) -> C(tree) {
    match tree {
        W[A, B].Sup { label: let a, children: let branches } =>
            step(a, branches, i => W.inductor[A, B](C, step, branches(i)))
    }
}

pub static@<u> Path: [A: Type@<u>, a: A, b: A] -> Type@<u> =
    [A, a, b] => @i -> A@[i = 0 => a, i = 1 => b];

pub static@<u> refl: [A: Type@<u>, a: A] -> Path[A, a, a] =
    [A, a] => @_ => a;

# 截断留在库里：证据不进入定义相等，宇宙也不必是集合。
pub static@<u> Subsingleton: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Path[A, a, b];
pub static@<u> UniquePath: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Subsingleton[Path[A, a, b]];

pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniquePath[A], p: Path[A, a, b], q: Path[A, a, b]
) -> Path[Path[A, a, b], p, q] {
    unique(a, b)(p, q)
}

# 维度没有对径。反转是把常值路径沿 p 运到另一端。
pub fn@<u> symm[A: Type@<u>, a: A, b: A](p: Path[A, a, b]) -> Path[A, b, a] {
    transport[A, a, b](x => Path[A, x, a], p, refl[A, a])
}

pub fn@<u, v> congr_arg[A: Type@<u>, B: Type@<v>, a: A, b: A](
    f: A -> B, p: Path[A, a, b]
) -> Path[B, f(a), f(b)] { @i => f(p@i) }

pub fn@<u, v> funext[A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)](
    h: (x: A) -> Path[B(x), f(x), g(x)]
) -> Path[(x: A) -> B(x), f, g] {
    @i => (x: A) => h(x)@i
}

# 表面不提供任意端点 coe。transport、transport_refl、Path.inductor 与 Path.inductor_refl 是 coe、hcom 与 fhcom 须实现的契约。
pub primitive fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Path[A, a, b], value: F(a)
) -> F(b);

pub primitive fn@<u, v> transport_refl[A: Type@<u>, a: A](
    F: A -> Type@<v>, value: F(a)
) -> Path[F(a), transport[A, a, a](F, refl[A, a], value), value];

pub fn@<u> compose[A: Type@<u>, a: A, b: A, c: A](
    p: Path[A, a, b], q: Path[A, b, c]
) -> Path[A, a, c] {
    transport[A, b, c](x => Path[A, a, x], q, p)
}

pub primitive fn@<u, v> Path.inductor[A: Type@<u>, a: A, b: A](
    C: (x: A, q: Path[A, a, x]) -> Type@<v>, base: C(a, refl[A, a]), p: Path[A, a, b]
) -> C(b, p);

pub primitive fn@<u, v> Path.inductor_refl[A: Type@<u>, a: A](
    C: (x: A, q: Path[A, a, x]) -> Type@<v>, base: C(a, refl[A, a])
) -> Path[C(a, refl[A, a]), Path.inductor[A, a, a](C, base, refl[A, a]), base];

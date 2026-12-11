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

# 第一阶段的同一类型（纯内涵 MLTT）。
# 第二阶段将 cubical 模块迁回 builtin 后，此处 Id 升级为立方内核表示，
# funext 保持同一签名并替换为由 Path 推导的普通定理。
pub primitive static@<u> Id: [A: Type@<u>, a: A, b: A] -> Type@<u>;
pub primitive static@<u> refl: [A: Type@<u>, a: A] -> Id[A, a, a];
pub primitive fn@<u, v> Id.inductor[A: Type@<u>, a: A, b: A](
    motive: (x: A, witness: Id[A, a, x]) -> Type@<v>,
    base: motive(a, refl[A, a]), proof: Id[A, a, b]
) -> motive(b, proof);

pub fn@<u, v> transport[A: Type@<u>, a: A, b: A](
    F: A -> Type@<v>, p: Id[A, a, b], value: F(a)
) -> F(b) {
    Id.inductor[A, a, b]((x, _) => F(x), value, p)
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

pub static@<u> UniqueId: [A: Type@<u>] -> Type@<u> =
    [A] => (a: A, b: A) -> Subsingleton[a ~= b];

pub fn@<u> squash[A: Type@<u>, a: A, b: A](
    unique: UniqueId[A], p: a ~= b, q: a ~= b
) -> (p ~= q) {
    unique(a, b)(p, q)
}

# 第一阶段以公设提供函数外延性；第二阶段迁回 cubical 后保持签名不变并改为定理。
pub axiom fn@<u, v> funext[
    A: Type@<u>, B: A -> Type@<v>, f: (x: A) -> B(x), g: (x: A) -> B(x)
](pointwise: (x: A) -> (f(x) ~= g(x))) -> (f ~= g);

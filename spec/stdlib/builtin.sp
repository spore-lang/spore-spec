# builtin 的公共入口。两个子模块各自拥有其声明。
pub import builtin.eq;
pub import builtin.path;
pub import builtin.eq.Eq;
pub import builtin.path.Path;

pub primitive static@<u> Type: Type@<u + 1>;
pub primitive static Unit: Type@<0>;

pub static@<u, v> Pi[A: Type@<u>, B: A -> Type@<v>]: Type@<u \/ v> =
    (x: A) -> B(x);
pub static@<u, v> Sigma[A: Type@<u>, B: A -> Type@<v>]: Type@<u \/ v> =
    (x: A, : B(x));

pub fn@<v> Unit.ind(C: Unit -> Type@<v>, at_unit: C(()), x: Unit) -> C(x) {
    at_unit
}

pub fn@<u, v, w> Sigma.ind[A: Type@<u>, B: A -> Type@<v>](
    C: Sigma[A, B] -> Type@<w>, at_pair: (x: A, y: B(x)) -> C((x, y)), s: Sigma[A, B]
) -> C(s) {
    at_pair(s.0, s.1)
}

pub type Empty { cases {} }

pub fn@<v> Empty.ind(C: Empty -> Type@<v>, x: Empty) -> C(x) {
    match x {}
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

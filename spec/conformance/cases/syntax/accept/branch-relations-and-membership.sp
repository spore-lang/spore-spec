type Narrow <: Parent {
    cases {
        A <: Parent.A;
        B <: Parent.B { field extra: Int; }
    }
}
type Items {
    cases {
        A: Type { pub static kind: Kind.Left = Kind.Left {}; }
        B: Type { pub static kind: Kind.Right = Kind.Right {}; cases { Leaf; } }
    }
}
type Family[n: Nat]: Type {
    cases { C[k: Nat] where C[k] <: Family[Succ { previous: k }], C[k] <: Other[k]; }
}
static following = 1;

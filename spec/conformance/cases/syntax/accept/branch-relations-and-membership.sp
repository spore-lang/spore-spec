type Narrow <: Parent {
    cases {
        case A <: Parent.A;
        case B <: Parent.B { field extra: Int; }
    }
}
type Wider :> Parent {
    cases {
        case A :> Parent.A;
        case B :> Parent.B;
        case Extra;
    }
}
type Items {
    cases {
        case A: Type { pub static kind: Kind.Left = Kind.Left {}; }
        case B: Type { pub static kind: Kind.Right = Kind.Right {}; cases { case Leaf; } }
    }
}
type Family[n: Nat]: Type {
    cases { case C[k: Nat] where C[k] <: Family[Succ { previous: k }], C[k] <: Other[k]; }
}
static following = 1;

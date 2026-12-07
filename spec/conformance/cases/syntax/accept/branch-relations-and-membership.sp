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
type Items { cases { case A: Kind.Left; case B: Kind.Right { cases { case Leaf; } } } }
type Family: Nat -> Type {
    cases { case C[n: Nat] where C[n] <: Family[Succ { previous: n }], C[n] <: Other[n]; }
}
static following = 1;

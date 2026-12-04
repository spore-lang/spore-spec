type Narrow {
    cases { case A ; case B { field extra: Int; } }
    impl A <: Parent.A;
    impl B <: Parent.B;
}
impl Narrow <: Parent;
type Wider {
    cases { case A ; case B ; case Extra; }
    impl A :> Parent.A;
    impl B :> Parent.B;
}
impl Wider :> Parent;
type Items { cases { case A: Kind.Left; case B: Kind.Right { cases { case Leaf; } } } }
type Family: Nat -> Type { cases { case C[n: Nat] ; }
impl[n: Nat] C[n] <: Family[Succ { previous: n }];
impl[n: Nat] C[n] <: Other[n]; }
static following = 1;

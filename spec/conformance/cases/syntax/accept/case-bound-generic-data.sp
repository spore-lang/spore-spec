type Vec[A: Type, n: Nat] {
    cases {
        pub case Nil <: Vec[A, Nat.Zero {}];
        pub case Cons[k: Nat] <: Vec[A, Nat.Succ { previous: k }] { field head: A; field tail: Vec[A, k]; }
    }
}
static xs: Vec[Int, Nat.Succ { previous: Nat.Zero {} }] =
    Vec[Int, Nat.Succ { previous: Nat.Zero {} }].Cons[Nat.Zero {}] { head: 1, tail: Vec[Int, Nat.Zero {}].Nil {} };

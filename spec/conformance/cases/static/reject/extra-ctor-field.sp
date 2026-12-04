type Nat {
    cases {
        pub case Zero {}
        pub case Succ { field previous: Nat; }
    }
}

static wrong: Nat = Nat.Zero { previous: Nat.Zero {} };

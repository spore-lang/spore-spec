type Nat {
    cases {
        Zero {}
        Succ { field previous: Nat; }
    }
}

static wrong: Nat = Nat.Zero { previous: Nat.Zero {} };

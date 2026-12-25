type Nat {
    cases {
        Zero;
        Succ { pub field previous: Nat; }
    }
}
static wrong: Nat = 0;

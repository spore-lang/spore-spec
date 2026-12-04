type Nat {
    cases {
        pub case Zero;
        pub case Succ { pub field previous: Nat; }
    }
}
static wrong: Nat = 0;

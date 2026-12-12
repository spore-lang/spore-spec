type Nat {
    cases {
        case Zero {}
        case Succ { field previous: Nat; }
    }
}

static wrong: Nat = Nat.Zero;

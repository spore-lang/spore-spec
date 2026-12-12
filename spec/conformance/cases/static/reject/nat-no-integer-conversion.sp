type Nat {
    cases {
        case Zero;
        case Succ { pub field previous: Nat; }
    }
}
static wrong: Nat = 0;

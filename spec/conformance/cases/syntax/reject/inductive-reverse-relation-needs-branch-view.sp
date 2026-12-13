type Added { pub field value: Int; }
type Closed :> Added { cases { case A; case B; } }
static wrong: Closed = Added { value: 1 };

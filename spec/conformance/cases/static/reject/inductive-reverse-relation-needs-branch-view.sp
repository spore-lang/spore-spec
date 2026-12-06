type Added { pub field value: Int; }
type Closed :> Added { cases { pub case A; pub case B; } }
static wrong: Closed = Added { value: 1 };

type Added { pub field value: Int; }
type Closed :> Added { cases { A; B; } }
static wrong: Closed = Added { value: 1 };

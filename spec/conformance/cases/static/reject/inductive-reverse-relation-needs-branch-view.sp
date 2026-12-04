type Added { pub field value: Int; } type Closed { cases { pub case A; pub case B; } }
impl Closed :> Added; static wrong: Closed = Added { value: 1 };

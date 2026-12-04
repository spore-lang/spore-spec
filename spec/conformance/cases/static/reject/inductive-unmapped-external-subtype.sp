type Closed { cases { pub case A; pub case B; } } type Added { pub field value: Int; }
impl Added <: Closed; static wrong: Closed = Added { value: 1 };

type Closed { cases { pub case A; pub case B; } } type Added <: Closed { pub field value: Int; }
 static wrong: Closed = Added { value: 1 };

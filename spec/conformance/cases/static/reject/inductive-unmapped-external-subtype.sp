type Closed { cases { A; B; } } type Added <: Closed { pub field value: Int; }
 static wrong: Closed = Added { value: 1 };

type Closed { cases { pub case A; pub case B; } } type Wrapped <: Closed.A;
 static value: Closed = Wrapped {};

type Closed { cases { case A; case B; } } type Wrapped <: Closed.A;
 static value: Closed = Wrapped {};

type Closed { cases { A; B; } }
type Wrapped <: Closed.A;
static value: Closed = Wrapped {};

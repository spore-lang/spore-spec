type Closed { cases { case A :> Wrapped; case B; } }
type Wrapped;
static value: Closed = Wrapped {};

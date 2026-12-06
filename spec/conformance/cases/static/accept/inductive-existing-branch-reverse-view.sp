type Closed { cases { pub case A :> Wrapped; pub case B; } }
type Wrapped;
static value: Closed = Wrapped {};

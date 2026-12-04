type Closed { cases { pub case A; pub case B; } } type Wrapped; impl Closed.A :> Wrapped; static value: Closed = Wrapped {};

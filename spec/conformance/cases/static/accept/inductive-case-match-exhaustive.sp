type Closed { cases { pub case A; pub case B; } } fn tag(value: Closed) -> Int { match value { Closed.A {} => 1, Closed.B {} => 2 } }

type Closed { cases { case A; case B; } } fn tag(value: Closed) -> Int { match value { Closed.A {} => 1, Closed.B {} => 2 } }

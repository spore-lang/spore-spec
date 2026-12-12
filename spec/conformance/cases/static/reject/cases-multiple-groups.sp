type Grouped { cases { case A; } type Helper; cases { case B; } } fn tag(x: Grouped) -> Int { match x { Grouped.A {} => 1, Grouped.B {} => 2 } }

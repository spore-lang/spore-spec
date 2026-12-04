type Grouped { cases { pub case A; } type Helper; cases { pub case B; } } fn tag(x: Grouped) -> Int { match x { Grouped.A {} => 1, Grouped.B {} => 2 } }

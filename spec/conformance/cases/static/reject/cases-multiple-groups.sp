type Grouped { cases { A; } type Helper; cases { B; } } fn tag(x: Grouped) -> Int { match x { Grouped.A {} => 1, Grouped.B {} => 2 } }

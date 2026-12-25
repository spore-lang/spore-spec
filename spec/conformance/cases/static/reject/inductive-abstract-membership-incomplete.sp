type Kind { pub field name: Str; cases { Left; Right; } }
type Item: Kind { static name: Str = "Item"; cases { A; B; } }

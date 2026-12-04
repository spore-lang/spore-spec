type Kind { pub field name: Str; cases { pub case Left; pub case Right; } }
type Item: Kind { static name: Str = "Item"; cases { case A; case B; } }

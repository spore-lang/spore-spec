type Kind { pub field name: Str; cases { case Left; case Right; } }
type Item: Kind { static name: Str = "Item"; }

type Kind { pub field name: Str; cases { case Left; case Right; } }
type Item: Kind.Left { field name: Str; }

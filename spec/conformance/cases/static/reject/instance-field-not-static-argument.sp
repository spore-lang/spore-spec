type Kind { pub field name: Str; cases { pub case Left; pub case Right; } }
type Item: Kind.Left { field name: Str; }

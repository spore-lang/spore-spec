type Kind { pub field name: Str; cases { Left; Right; } }
type Item: Kind.Left { field name: Str; }

type Kind { pub field name: Str; cases { pub case Left; pub case Right; } }
type Item { cases { pub case A: Kind.Left { pub static name: Str = "A"; } } } static wrong: Kind = Item.A {};

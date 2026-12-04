type Kind { pub field name: Str; cases { pub case Left; pub case Right; } }
type Item { cases { pub case A: Kind.Left { pub static name: Str = "A"; } pub case B: Kind.Right { pub static name: Str = "B"; } } } static wrong: Kind = Item;

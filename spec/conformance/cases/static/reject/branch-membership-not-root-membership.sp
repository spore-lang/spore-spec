type Kind { pub field name: Str; cases { case Left; case Right; } }
type Item { cases { case A: Kind.Left { pub static name: Str = "A"; } case B: Kind.Right { pub static name: Str = "B"; } } } static wrong: Kind = Item;

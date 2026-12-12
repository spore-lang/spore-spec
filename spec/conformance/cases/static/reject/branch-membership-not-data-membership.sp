type Kind { cases { case Left; } }
type Item { cases { case A { pub static kind: Kind = Kind.Left {}; } } }
static wrong: Kind = Item.A {};

type Kind { cases { Left; } }
type Item { cases { A { pub static kind: Kind = Kind.Left {}; } } }
static wrong: Kind = Item.A {};

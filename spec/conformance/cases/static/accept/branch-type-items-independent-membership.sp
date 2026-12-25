type Kind { pub field name: Str; cases { Left; Right; } }
type Item {
    cases {
        A { pub static kind: Kind.Left = Kind.Left { name: "A" }; }
        B { pub static kind: Kind.Right = Kind.Right { name: "B" }; }
    }
}
static a: Kind = Item.A.kind;
static b: Kind = Item.B.kind;
static value: Item = Item.A {};

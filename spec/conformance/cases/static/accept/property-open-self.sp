type Base { pub property unchanged: Self = self; }
type Tagged <: Base { pub field tag: Int; }
static source = Tagged { tag: 3 };
static retained: Tagged = source.unchanged;
static view: Base = source;
static parent: Base = view.unchanged;

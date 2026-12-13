type Base {
    method current() -> Self { self }
    pub property unchanged: Self = current();
}
type Tagged <: Base { pub field tag: Int; }
static source = Tagged { tag: 3 };
static retained: Tagged = source.unchanged;
static view: Base = source;
static parent: Base = view.unchanged;

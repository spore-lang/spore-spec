type Base { pub field read: () -> Int; }
type Child <: Base {}
static left: Base = Base { read: () => 0 };
static right: Base = Child { read: () => 1 };
static wrong: (left ~= right) = builtin.refl;

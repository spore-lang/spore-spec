type Base { pub method read() -> Int { 1 } }
type Child { pub method read() -> Int { 1 + 0 } }
impl Child <: Base;
static left: Base = Base {};
static right: Base = Child {};
static same: (left ~= right) = builtin.path.refl;

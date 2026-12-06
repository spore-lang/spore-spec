type Base { pub method read() -> Int { 1 } }
type Child <: Base {}
static left: Base = Base {};
static right: Base = Child {};
static same: (left ~= right) = builtin.refl;

type Base { pub method read() -> Int { 0 } }
type Child { pub method read() -> Int { 1 } }
impl Child <: Base;
static left: Base = Base {};
static right: Base = Child {};
static wrong: (left ~= right) = builtin.path.refl;

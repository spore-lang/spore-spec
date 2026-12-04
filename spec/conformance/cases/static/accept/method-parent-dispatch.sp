type Base { pub method read() -> Int { 0 } }
type Child { pub method read() -> Int { 1 } }
impl Child <: Base;
static value: Base = Child {};
static actual: (value.read() ~= 1) = builtin.path.refl;

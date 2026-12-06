type Base { pub method read() -> Int { 0 } }
type Child <: Base { pub method read() -> Int { 1 } }
static value: Base = Child {};
static actual: (value.read() ~= 1) = builtin.refl;

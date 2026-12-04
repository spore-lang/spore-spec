type Base {
    pub method read() -> Int { 0 }
    pub method zero() -> (self.read() ~= 0) { builtin.path.refl }
}
type Child { pub method read() -> Int { 1 } }
impl Child <: Base;
static invalid: Child = Child {};

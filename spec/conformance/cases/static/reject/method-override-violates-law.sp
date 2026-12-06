type Base {
    pub method read() -> Int { 0 }
    pub method zero() -> (self.read() ~= 0) { builtin.refl }
}
type Child <: Base { pub method read() -> Int { 1 } }

static invalid: Child = Child {};

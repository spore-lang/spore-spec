type Base { pub field value: Int = 1; }
type Rich { pub field value: Int = 2; pub field extra: Bool; }
impl Rich <: Base;
type F;
F: Base;
F: Rich { pub static extra: Bool = true; };
static retained: (F.value ~= 1) = builtin.path.refl;

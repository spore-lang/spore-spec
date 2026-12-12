type Base { pub field value: Int = 1; }
type Rich <: Base { pub field extra: Bool; }
type F: Rich { pub static extra: Bool = true; }
F: Base;
static retained: (F.value ~= 1) = refl(1);

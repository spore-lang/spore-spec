type Base { pub field value: Int = 1; }
type Rich <: Base { pub field extra: Bool; }
type F { pub static rich: Rich = Rich { extra: true }; }
F.rich: Base;
static retained: (F.rich.value ~= 1) = refl(1);

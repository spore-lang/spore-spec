type Base { pub field value: Int; }
type Rich <: Base { pub field extra: Bool; }
type F { pub static rich: Rich = Rich { value: 1, extra: true }; }
F.rich: Base;
static base: Base = F.rich;
static rich: Rich = F.rich;

type Base { pub field value: Int; }
type Rich <: Base { pub field extra: Bool; }

type F;
F: Base { pub static value: Int = 1; };
F: Rich { pub static extra: Bool = true; };
static base: Base = F;
static rich: Rich = F;

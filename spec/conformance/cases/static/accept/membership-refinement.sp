type Base { pub field value: Int; }
type Rich <: Base { pub field extra: Bool; }
type F: Rich {
    pub static value: Int = 1;
    pub static extra: Bool = true;
}
F: Base;
static base: Base = F;
static rich: Rich = F;

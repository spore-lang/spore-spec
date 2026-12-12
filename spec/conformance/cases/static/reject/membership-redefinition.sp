type Base { pub field value: Int; }
type Rich <: Base { pub field extra: Bool; }
type F: Rich {
    pub static value: Int = 1;
    pub static value: Int = 2;
    pub static extra: Bool = true;
}

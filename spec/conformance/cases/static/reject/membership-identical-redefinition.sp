type C { pub field value: Int; }
type F { pub static value: Int = 1; }
F: C { pub static value: Int = 1; };

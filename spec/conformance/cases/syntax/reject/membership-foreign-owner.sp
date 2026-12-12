module foreign { pub type F; }
type C { pub field value: Int; }
foreign.F: C { pub static value: Int = 1; };

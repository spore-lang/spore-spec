type Label { pub field name: Str; }
type F where F: Type@<0> { pub static name: Str = "matches the field"; }
F: Label;

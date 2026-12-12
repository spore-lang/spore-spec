type C { pub field value: Int; }
type F { pub static value: Int = 1; }
static Alias = F;
Alias: C { pub static value: Int = 2; };

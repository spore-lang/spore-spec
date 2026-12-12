type Tagged { pub field value: Int; pub field tag: Int; }
static a = Tagged { value: 47, tag: 12 };
static b = Tagged { value: 47, tag: 99 };
static wrong: a ~= b = refl(a);

type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }

static left: Rich = Rich { value: 1, tag: true };
static right: Rich = Rich { value: 1, tag: false };
static wrong: (left ~= right) = builtin.refl;

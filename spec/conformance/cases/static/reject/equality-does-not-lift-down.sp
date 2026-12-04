type Base { pub field value: Int; }
type Rich { pub field tag: Bool; }
impl Rich <: Base;
static left: Rich = Rich { value: 1, tag: true };
static right: Rich = Rich { value: 1, tag: false };
static wrong: (left ~= right) = builtin.path.refl;

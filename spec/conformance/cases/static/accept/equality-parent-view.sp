type Base { pub field value: Int; }
type Rich { pub field tag: Bool; }
impl Rich <: Base;
static left: Base = Rich { value: 1, tag: true };
static right: Base = Rich { value: 1, tag: false };
static same: (left ~= right) = builtin.path.refl;

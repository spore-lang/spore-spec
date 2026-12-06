type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }

static left: Base = Rich { value: 1, tag: true };
static right: Base = Rich { value: 1, tag: false };
static same: (left ~= right) = builtin.refl;

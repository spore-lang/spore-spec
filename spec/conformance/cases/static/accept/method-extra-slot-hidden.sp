type Unit;
type Rich <: Unit { pub field hidden: Int; pub method read() -> Int { self.hidden } }

static left: Unit = Rich { hidden: 1 };
static right: Unit = Rich { hidden: 2 };
static same: (left ~= right) = builtin.refl;

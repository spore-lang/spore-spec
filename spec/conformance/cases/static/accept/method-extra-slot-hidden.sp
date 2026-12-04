type Unit;
type Rich { pub field hidden: Int; pub method read() -> Int { self.hidden } }
impl Rich <: Unit;
static left: Unit = Rich { hidden: 1 };
static right: Unit = Rich { hidden: 2 };
static same: (left ~= right) = builtin.path.refl;

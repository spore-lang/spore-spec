type Base { pub field x: Int; }
type Rich <: Base { pub field y: Int; }
type Forward[m] where m: Base, m: Rich { pub field n: Int = m.y; }
type Reverse[m] where m: Rich, m: Base { pub field n: Int = m.y; }
static pair = Rich { x: 1, y: 3 };
static total = Forward[pair] {}.n + Reverse[pair] {}.n;

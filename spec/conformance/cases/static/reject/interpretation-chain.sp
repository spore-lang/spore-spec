type Inner { as Int = 42; }
type Outer { as Inner = Inner {}; }
static wrong: Int = Outer {} as Int;

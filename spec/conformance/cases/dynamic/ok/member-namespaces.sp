type Counter {
    pub field value: Int;
    pub property step: Int = 1;
    pub static step = 10;

    pub method next() -> Int { value + step }
    pub fn next(x: Counter) -> Int { x.next() + Counter.step }

    pub overload shift { Int.negate; }
    pub method shift(n: Int) -> Int { next() + n }
}

static c = Counter { value: 2 };
static bound = c.next;
static associated = Counter.next;
static instance = bound();
static forwarded = associated(c);
static shifted = c.shift(4);
static negated = Counter.shift(4);

type Child <: Counter { pub static next = 20; }
static inherited = Child { value: 5 }.next() + Child.next;

fn other_two() -> Int { 2 }
fn two() -> Int = other_two;
fn factory() -> (() -> Int) { two }
fn from_factory() -> Int = factory();
fn increment(n: Int) -> Int = x => x + 1;
fn plus_two(n: Int) -> Int = {
    let offset = from_factory();
    x => x + offset
};

type Counter {
    pub field initial: Int;
    pub field step: Int -> Int;
    pub method advance(n: Int) -> Int = self.step;
    pub method read() -> Int = () => self.initial;
    pub method next() -> Int { self.advance(self.read()) }
}

static counter = Counter { initial: two(), step: increment };
static bound: Int -> Int = counter.advance;
static first: Int = counter.next();
static second: Int = bound(first);
static third: Int = plus_two(second);

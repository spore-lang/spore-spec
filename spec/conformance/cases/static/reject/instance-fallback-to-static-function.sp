type Counter { pub fn make() -> Counter { Counter {} } }
static counter = Counter {};
static wrong = counter.make();

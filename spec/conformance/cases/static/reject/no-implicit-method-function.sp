type Counter {
    pub field value: Int;
    pub method get() -> Int { self.value }
}
static wrong: Counter -> Int = Counter.get;

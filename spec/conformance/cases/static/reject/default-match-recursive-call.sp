type Counter {
    pub field value: Int;
    method check() -> Bool { test(self) }
    match = check();
}
fn test(c: Counter) -> Bool { if c { true } else { false } }

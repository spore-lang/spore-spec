type Counter {
    pub field value: Int;
    match = test(self);
}
fn test(c: Counter) -> Bool { if c { true } else { false } }

type Counter {
    pub fn make() -> Counter { Counter {} }
    method wrong() -> Counter { Self.make() }
}

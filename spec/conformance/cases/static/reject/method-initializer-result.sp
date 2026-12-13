type Counter {
    pub field stored: Int;
    pub method read() -> Int = self.stored;
}

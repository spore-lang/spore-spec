type Range {
    pub field low: Int;
    pub field high: Int;
    pub method valid() -> Bool { self.low <= self.high }
    match = self.valid();
}
fn check(value: Range) -> Int { if value { 1 } else { 0 } }

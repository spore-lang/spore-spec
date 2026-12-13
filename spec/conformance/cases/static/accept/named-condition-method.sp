type Range {
    pub field low: Int;
    pub field high: Int;
    pub method valid() -> Bool { self.low <= self.high }
}
fn check(value: Range) -> Int { if value.valid() { 1 } else { 0 } }
fn use(value: Range, h: when (value.valid())) -> Int { 1 }

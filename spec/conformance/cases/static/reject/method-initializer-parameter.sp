type Offset {
    pub field amount: Int;
    pub method add(x: Int) -> Int = y => self.amount + x + y;
}

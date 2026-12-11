type Ratio {
    pub field divisor: Int;
    as Int = 1 / self.divisor;
}

type Ratio {
    pub field divisor: Int;
    as (Int -> Int) = n => n / self.divisor;
}

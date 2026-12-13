type Ratio {
    pub field divisor: Int;
    as fn: (Int -> Int) = n => n / divisor;
}

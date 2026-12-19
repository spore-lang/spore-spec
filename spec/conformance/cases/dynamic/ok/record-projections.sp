type Digit {
    pub field radix: Int = 10;
    pub field n: Int;
    pub field lower: when (n >= 0);
    pub field upper: when (n < radix);
    as super = n;
}
fn decimal(x: Int, lo: when (x >= 0), hi: when (x < 10)) -> Digit {
    Digit { n: x, lower: lo, upper: hi }
}
fn classify(value: Digit) -> Int { match value { 7 => value.radix, _ => 0 } }
static seven = decimal(7, (), ());
static base: Int = seven;
static found: Int = classify(seven);
static hex = Digit { radix: 16, n: 7, lower: (), upper: () };
static radix: Int = classify(hex);

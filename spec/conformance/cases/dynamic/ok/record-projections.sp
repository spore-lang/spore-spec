type Digit {
    pub field radix: Int = 10;
    pub field n: Int;
    pub field lower: when (n >= 0);
    pub field upper: when (n < radix);
    as super = n;
    from n;
}
fn digit(x: Int, lo: when (x >= 0), hi: when (x < 10)) -> Digit { x }
fn classify(value: Digit) -> Int { match value { 7 => value.radix, _ => 0 } }
static seven: Digit = 7;
static base: Int = seven;
static found: Int = classify(seven);
static hex: Digit = Digit { radix: 16, n: 10, lower: (), upper: () };
static preserved: Digit = hex;
static radix: Int = preserved.radix;

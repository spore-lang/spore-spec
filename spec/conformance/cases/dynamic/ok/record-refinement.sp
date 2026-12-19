type Octet {
    pub field raw: Int;
    pub erased field lower: when (raw >= 0);
    pub erased field upper: when (raw < 256);
    refines raw;
}
static Slash = Octet when (47 = self);
fn checked(n: Int) -> Octet { if n >= 0, n < 256 { n } else { 0 } }
fn widen(b: Octet) -> Int when self >= 0 { b }
fn classify(b: Octet) -> Int { match b { 47 => 1, let other => other.raw } }
static slash: Slash = 47;
static matched = classify(slash);
static high: Int = widen(checked(255));
static outside = classify(checked(256));

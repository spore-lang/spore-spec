static initial = 1;
type T {
    static initial = 2;
    pub field n: Int = initial;
    overload negate { Int.negate; }
    pub fn read() -> Int { T.negate(initial) + T.initial }
}
static total = T {}.n * 10 + T.read();

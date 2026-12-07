fn byte_range(x: Int) -> Bool {
    if x >= 0, x < 256 { true } else { false }
}
static Byte = Int when byte_range(self);
type List[A: Type] {
    cases {
        pub case End;
        pub case Item { pub field value: A; pub field rest: List[A]; }
    }
}
fn as_byte(x: Int) -> Byte {
    if byte_range(x) { x } else { 0 }
}
fn starts_with_slash(xs: List[Byte]) -> Int {
    match xs {
        List[Byte].Item { value: 47, rest: _ } => 1,
        _ => 0
    }
}
fn check(x: Int) -> Int {
    starts_with_slash(List[Byte].Item { value: as_byte(x), rest: List[Byte].End {} })
}
static slash: Int = check(47);
static other: Int = check(46);
static outside: Int = as_byte(256).value;

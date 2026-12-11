type Inner { as Int = 42; }
type Outer { as Inner = Inner {}; }
fn unwrap(outer: Outer) -> Int {
    let inner: Inner = outer as _;
    inner as _
}
static number = Outer {} as Inner as Int;

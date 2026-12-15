effect Choice { fn left() -> Bool; }
fn pick[A: Type](x: A, y: A) -[Choice]-> A {
    if Choice.left() { x } else { y }
}
static selected: Type@<0> = handle pick[Type@<0>](Int, Str) {
    Choice.left() => k => k(true)
};

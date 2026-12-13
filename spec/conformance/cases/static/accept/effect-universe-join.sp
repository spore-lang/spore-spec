effect@<u> State[S: Type@<u>] {
    fn get() -> S;
    fn put(x: S) -> Unit;
}
effect SendType { fn send(T: Type@<0>) -> Unit; }
static small: Type@<0> = () -[State@<0>[Int]]-> Unit;
static inferred: Type@<1> = () -[State[Type@<0>]]-> Unit;
static joined: Type@<1> = Int -[State[Int], SendType, SendType]-> Int;
static pure: Type@<0> = Int -[]-> Int;

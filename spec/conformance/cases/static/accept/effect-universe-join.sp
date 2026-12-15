effect State[S: Type@<0>] {
    fn get() -> S;
    fn put(x: S) -> Unit;
}
effect Send { fn send(erased n: Int) -> Unit; }
static small: Type@<0> = () -[State[Int]]-> Unit;
static inferred: Type@<1> = () -[State[Int]]-> Type@<0>;
static joined: Type@<0> = Int -[State[Int], Send, Send]-> Int;
static pure: Type@<0> = Int -[]-> Int;

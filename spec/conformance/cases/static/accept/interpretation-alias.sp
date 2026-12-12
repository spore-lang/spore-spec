static Endo = Int -> Int;
type Increment {
    as Endo = n => n + 1;
}
fn run(f: Increment, x: Int) -> Int { f(x) }

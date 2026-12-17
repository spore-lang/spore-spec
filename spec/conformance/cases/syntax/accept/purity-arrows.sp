fn pure(x: Int) -> Int { x }
fn run(x: Int) ~> Int { x }
fn apply[p: Purity](f: Int -[p]-> Int, x: Int) -[p]-> Int { f(x) }
fn compose[p: Purity, q: Purity](f: Int -[p]-> Int, g: Int -[q]-> Int) -> (Int -[p \/ q]-> Int) {
    x => g(f(x))
}
static explicit_pure: () -[Pure]-> Int = () => 1;
static explicit_runtime: () -[Runtime]-> Int = () => 1;
static grouped: (A: Type) -[Pure \/ (Runtime \/ Pure)]-> A = (A) => A;

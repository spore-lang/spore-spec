effect Ask { fn get() -> Int; }
fn constant() -[Ask, Diverge]-> Int { 42 }
fn wrap(f: () -[Ask]-> Int) -[Diverge]-> (() -[Ask]-> Int) { f }
type Reader {
    field get: () -[Ask]-> Int;
    method constant() -[Ask]-> Int = 42;
}
axiom fn opaque() -[Ask]-> Int;
static Callback = () -[Ask]-> Int;

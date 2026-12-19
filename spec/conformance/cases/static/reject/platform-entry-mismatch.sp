static App = Str ~> Int;
type Exports { pub field run: () ~> Int; }
fn connect(app: App) -> Exports { Exports { run: () => app("text") } }
fn main(n: Int) ~> Int { n }
static linked = connect(main);

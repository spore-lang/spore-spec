import cubical;

type Base { pub field value: Int; }
type Rich <: Base { pub field tag: Bool; }
static rich: Rich = Rich { value: 1, tag: true };
fn use_function(f: (x: Base) -> Int) -> ((x: Rich) -> Int) { f }
fn use_id(p: Id[Rich, rich, rich]) -> Id[Base, rich, rich] { p }
fn use_path(p: cubical.Path[Rich, rich, rich]) -> cubical.Path[Base, rich, rich] { p }

type Info[path: Str]: Type@<0> { field found: Bool; }
effect Inspect { fn path(name: Str) -> Info[name]; }
fn read(name: Str) -[Inspect]-> Info[name] { Inspect.path(name) }

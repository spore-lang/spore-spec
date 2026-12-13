type Info[path: Str] { field found: Bool; }
effect Inspect { fn path(name: Str) -> Info[name]; }
fn read(name: Str) -[Inspect]-> Info[name] { Inspect.path(name) }

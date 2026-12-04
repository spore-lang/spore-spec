type Choice { cases { pub case A { pub field id: Int; } pub case B; } } type Extra { pub field tag: Str; }
impl Extra <: Choice.A; fn tag(x: Choice) -> Int { match x { Choice.A { id: let id } => id, Choice.B {} => 0 } } static result = tag(Extra { id: 1, tag: "extra" });

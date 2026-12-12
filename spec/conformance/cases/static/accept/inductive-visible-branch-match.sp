type Choice { cases { case A; case B; } }
type TaggedA <: Choice.A { pub field tag: Int; }

fn tag(value: Choice) -> Int { match value { Choice.A {} => 1, Choice.B {} => 2 } }
static result: Int = tag(TaggedA { tag: 9 });

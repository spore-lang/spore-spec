type Choice { cases { pub case A; pub case B; } }
type TaggedA <: Choice.A { pub field tag: Int; }

fn hidden(value: Choice) -> Int { match value { TaggedA { tag: let tag } => tag, _ => 0 } }

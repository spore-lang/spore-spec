type Choice { cases { pub case A; pub case B; } }
type TaggedA { pub field tag: Int; }
impl TaggedA <: Choice.A;
fn hidden(value: Choice) -> Int { match value { TaggedA { tag: let tag } => tag, _ => 0 } }

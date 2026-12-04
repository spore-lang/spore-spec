type Choice { cases { pub case A; pub case B; } }
type TaggedA { pub field tag: Int; }
impl TaggedA <: Choice.A;
fn tag(value: Choice) -> Int { match value { Choice.A {} => 1, Choice.B {} => 2 } }
static result: Int = tag(TaggedA { tag: 9 });

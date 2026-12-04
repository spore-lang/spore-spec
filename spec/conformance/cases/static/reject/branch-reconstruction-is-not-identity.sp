type Choice {
    cases { pub case Some { pub field value: Int; } }
    pub method read() -> Int { 0 }
}
type TaggedSome {
    pub field tag: Str;
    pub method read() -> Int { 1 }
}
impl TaggedSome <: Choice.Some;
static original: Choice.Some = TaggedSome { value: 1, tag: "keep" };
fn reconstruction() -> (Choice.Some { value: original.value } ~= original) { builtin.path.refl }

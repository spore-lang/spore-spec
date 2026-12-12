type Choice {
    cases { pub case Some { pub field value: Int; pub field read: () -> Int; } }
}
type TaggedSome <: Choice.Some {
    pub field tag: Str;
}
static original: Choice.Some = TaggedSome { value: 1, tag: "keep", read: () => 1 };
fn reconstruction() -> (
    Choice.Some { value: original.value, read: () => 0 } ~= original
) { refl(original) }

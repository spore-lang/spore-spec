type Choice {
    cases { pub case Some { pub field value: Int; } }
}
type TaggedSome <: Choice.Some { pub field tag: Str; }

static original: Choice.Some = TaggedSome { value: 1, tag: "keep" };
fn reconstruction() -> (
    Choice.Some { value: original.value } ~= original
) { refl(original) }

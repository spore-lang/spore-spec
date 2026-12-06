type Counter {
    pub field value: Int;
    pub fn keep[T <: Counter](value: T) -> T { value }
}
type TaggedCounter <: Counter { pub field tag: Str; }

static original: TaggedCounter = TaggedCounter { value: 1, tag: "requests" };
static retained: TaggedCounter = Counter.keep[TaggedCounter](original);

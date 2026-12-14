effect Ask { fn get() -> Int; }
type Witnessed {
    pub field value: Int;
    pub erased field note: Int;
}
fn build() -[Ask]-> Witnessed {
    Witnessed { value: 42, note: Ask.get() }
}
static aborted = handle { build().value } { Ask.get() => _ => 7 };
static resumed = handle { build().value } { Ask.get() => k => k(1) + 1 };

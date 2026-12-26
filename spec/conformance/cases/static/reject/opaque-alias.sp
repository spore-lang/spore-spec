module source {
    pub static Element = Int;
    pub static value: Element = 42;
}

static Local = source.Element;
static exposed: Local = 42;

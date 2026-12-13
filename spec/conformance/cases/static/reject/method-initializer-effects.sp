effect Ask { fn get() -> Int; }
type Reader {
    pub field source: () -[Ask]-> Int;
    pub method read() -> Int = self.source;
}

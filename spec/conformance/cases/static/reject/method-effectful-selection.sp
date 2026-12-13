effect Ask { fn source() -> (() -> Int); }
type Reader {
    pub method read() -[Ask]-> Int = perform Ask.source();
}

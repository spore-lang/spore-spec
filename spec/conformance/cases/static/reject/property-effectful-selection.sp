effect Ask { fn source() -> (() -> Int); }
type Reader {
    pub property read: () -> Int = Ask.source();
}

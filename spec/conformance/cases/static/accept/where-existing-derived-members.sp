type Existing where Existing <: Reader {
    pub field stored: Int;
    pub property size: Int = stored;
    pub method read() -> Int { self.stored }
}
type Reader {
    pub field size: Int;
    pub field read: () -> Int;
}
static view: Reader = Existing { stored: 4 };

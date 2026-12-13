type Existing {
    pub field stored: Int;
    pub property size: Int = self.stored;
    pub method read() -> Int { self.stored }
}
type Reader where Reader :> Existing {
    pub field size: Int;
    pub field read: () -> Int;
}
static view: Reader = Existing { stored: 4 };

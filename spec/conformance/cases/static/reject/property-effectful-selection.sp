fn source() ~> (() -> Int) { () => 1 }
type Reader {
    pub property read: () -> Int = source();
}

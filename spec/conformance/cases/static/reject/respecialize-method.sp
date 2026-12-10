type Reader { pub field read: () -> Int; }
type Stored <: Reader {
    pub field stored: Int;
    pub method read() -> Int { self.stored }
}
type Scaled where Scaled <: Stored {
    pub field scale: Int;
    pub method read() -> Int { self.stored * self.scale }
}

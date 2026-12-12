type Reader { pub field read: () -> Int; }
type Stored <: Reader {
    pub field stored: Int;
    pub method read() -> Int { self.stored }
}
static left: Reader = Stored { stored: 1 };
static right: Reader = Stored { stored: 2 };
static wrong: (left ~= right) = refl(left);

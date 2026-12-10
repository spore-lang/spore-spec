type Reader {
    pub field read: () -> Int = () => 0;
    pub method read_twice() -> Int { self.read() + self.read() }
}

type StoredReader <: Reader {
    pub field stored: Int;
    pub method read() -> Int { self.stored }
}

type ConstantReader <: Reader {
    pub property read: () -> Int = () => 42;
}

static source = StoredReader { stored: 7 };
static bound: () -> Int = source.read;
static stored: Reader = source;
static constant: Reader = ConstantReader {};
static fallback = Reader {}.read_twice();
static supplied = Reader { read: () => 3 }.read_twice();
static extracted = bound();
static twice = stored.read_twice();
static other = constant.read_twice();

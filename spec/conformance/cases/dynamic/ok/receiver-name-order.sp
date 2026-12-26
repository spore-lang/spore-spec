static n = 1;

type T[value: Int] {
    pub property value: Int = 3;
    pub static n = 2;
    pub method outer() -> Int { n }
    pub method read() -> Int { value }
    pub method local() -> Int {
        fn read() -> Int { 4 }
        read()
    }
}

static t = T[5] {};
static outer = t.outer();
static instance = t.read();
static local = t.local();

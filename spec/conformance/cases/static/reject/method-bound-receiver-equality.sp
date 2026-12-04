type Reader { pub method read() -> Int; }
type Stored { pub field value: Int; pub method read() -> Int { self.value } }
impl Stored <: Reader;
static left: Reader = Stored { value: 1 };
static right: Reader = Stored { value: 2 };
static wrong: (left ~= right) = builtin.path.refl;

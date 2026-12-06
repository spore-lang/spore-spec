type Reader { pub field read: () -> Int; }
type Stored <: Reader { pub field value: Int; }
static left: Reader = Stored { value: 1, read: () => 1 };
static right: Reader = Stored { value: 2, read: () => 2 };
static wrong: (left ~= right) = builtin.refl;

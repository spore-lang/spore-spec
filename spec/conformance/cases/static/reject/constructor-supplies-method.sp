type Reader { pub field read: () -> Int = () => 0; }
type Fixed <: Reader { pub method read() -> Int { 1 } }
static invalid = Fixed { read: () => 1 };

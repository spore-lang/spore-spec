type Base { pub method read() -> Int { 0 } }
type Child <: Base { pub property read: () -> Int = () => 0; }

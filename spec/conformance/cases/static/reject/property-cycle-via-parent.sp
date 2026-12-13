type Parent {
    pub field n: Int;
    pub method read() -> Int { self.n }
}
type Child <: Parent {
    pub property n: Int = read();
}

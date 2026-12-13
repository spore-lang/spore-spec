type Mapper {
    pub field op: Int -> Int;
    pub static op: Int -> Int = x => x + 1;
    pub property at_zero: Int = op(0);
    as fn = op;
    pub method apply_after(op: Int -> Int, x: Int) -> Int {
        Mapper.op(self.op(op(x)))
    }
    pub method keep() -> Self { self }
    pub property valid: Type@<0> = Int when self > 0;
}

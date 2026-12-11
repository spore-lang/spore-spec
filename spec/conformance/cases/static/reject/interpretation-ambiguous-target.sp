type Triple[A: Type, B: Type, C: Type] {
    pub field left: A;
    pub field middle: B;
    pub field right: C;
    as A = self.left;
    as B = self.middle;
    as C = self.right;
}
fn ambiguous[B: Type](p: Triple[Int, B, Int]) -> Int { p as Int }

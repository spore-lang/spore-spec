type Pair[A: Type, B: Type] {
    pub field left: A;
    pub field right: B;
    as A = self.left;
    as B = self.right;
}
fn ambiguous(p: Pair[Int, Int]) -> Int { p }

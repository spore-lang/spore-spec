type Monoid[A: Type] {
    pub field unit: A;
    pub field op: (A, A) -> A;
}
type Sum: Monoid[Int] {
    pub static unit: Int = 0;
    pub fn op(x: Int, y: Int) -> Int { x + y }
}

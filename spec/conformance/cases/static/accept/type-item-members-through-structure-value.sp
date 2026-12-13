type Operations { pub field run: Int -> Int; }
type RefinedOperations <: Operations;
type Carrier {
    pub fn run(value: Int) -> Int { value + 1 }
    pub static operations: RefinedOperations = RefinedOperations { run: Carrier.run };
}
static operations: Operations = Carrier.operations;
static answer: Int = operations.run(41);

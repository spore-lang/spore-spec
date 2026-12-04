type Operations { pub field run: Int -> Int; }
type RefinedOperations ;
impl RefinedOperations <: Operations;
type Carrier: RefinedOperations {
    pub fn run(value: Int) -> Int { value + 1 }
}
static operations: Operations = Carrier;
static answer: Int = operations.run(41);

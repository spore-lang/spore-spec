axiom static assumed: (1 ~= 1);
type Witnessed {
    pub field value: Int;
    pub erased field proof: (1 ~= 1);
}
fn build(x: Int) -> Witnessed { Witnessed { value: x, proof: assumed } }
static answer: Int = build(42).value;

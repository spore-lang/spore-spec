type Checked {
    pub field n: Int;
    pub field left: when (n > 0);
    pub field right: when (n > 0);
}
fn ambiguous(x: Checked) -> when (x.n > 0) { _ }

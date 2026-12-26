type Checked {
    pub field n: Int;
    pub field z: when (n > 0);
    pub field a: when (n > 0);
}
static Positive = Int when self > 0;
fn pick(x: Checked) -> Positive { x.n }
fn first(x: Checked) -> (pick(x).valid ~= x.z) { refl(x.z) }

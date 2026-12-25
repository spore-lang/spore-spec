type Root {
    pub static step: Int = 1;
    cases { Leaf; }
}
static wrong = Root.Leaf.step;

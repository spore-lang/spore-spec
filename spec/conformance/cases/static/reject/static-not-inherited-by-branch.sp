type Root {
    pub static step: Int = 1;
    cases { case Leaf; }
}
static wrong = Root.Leaf.step;

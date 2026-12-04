type Root {
    pub static step: Int = 1;
    cases { pub case Leaf; }
}
static wrong = Root.Leaf.step;

cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad(n: Node) -> (n ~~ n) {
    Path.refl(n)
}

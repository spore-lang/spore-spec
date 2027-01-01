cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad() -> Node {
    rec {
        let a: Node = b;
        let b: Node = a;
        a
    }
}

cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad() -> Node {
    rec {
        let a = Node { value: b.value + 1, next: b };
        let b = Node { value: 2, next: a };
        a
    }
}

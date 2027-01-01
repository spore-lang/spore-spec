cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad() -> Node {
    rec {
        let a: Node = rec {
            let b = Node { value: 1, next: a };
            b
        };
        a
    }
}

pub cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

cyclic type Ring {
    cases {
        Tip;
        Link { pub field value: Int; pub field next: Ring; }
    }
}

cyclic type CallbackNode {
    pub field value: Int;
    pub field get: () -> Int;
    pub field next: CallbackNode;
}

fn link(v: Int, next: Node) -> Node {
    Node { value: v, next: next }
}

fn two_ring() -> Node {
    rec {
        let a = link(1, b);
        let b = Node { value: 2, next: a };
        a
    }
}

fn closure_ring() -> Int {
    let root = rec {
        let read: () -> Int = () => node.value;
        let node = CallbackNode { value: 21, get: read, next: node };
        node
    };
    root.get() + root.next.value
}

fn sum_steps(n: Node, steps: Nat) -> Int {
    match steps {
        Nat.Zero {} => 0,
        Nat.Succ { previous: let k } => n.value + sum_steps(n.next, k),
    }
}

fn ring_refl(n: Node) -> (n ~= n) {
    refl(n)
}

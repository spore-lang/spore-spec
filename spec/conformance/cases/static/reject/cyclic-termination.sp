cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn loop_pure(n: Node) -> Int {
    n.value + loop_pure(n.next)
}

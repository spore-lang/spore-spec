cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

fn bad(n: Node) ~> Ref[Node] {
    Ref.new(n)
}

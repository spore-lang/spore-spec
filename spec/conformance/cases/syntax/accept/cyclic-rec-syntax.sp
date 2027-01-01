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

fn build() -> Node {
    let cyclic = 1;
    rec {
        let a = Node { value: cyclic, next: b };
        let b = Node { value: 2, next: a };
        a
    }
}

static rec = build();

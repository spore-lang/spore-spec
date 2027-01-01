cyclic type Node {
    pub field value: Int;
    pub field next: Node;
}

cyclic type Graph {
    cases {
        Tip;
        Link { pub field weight: Int; pub field next: Graph; }
    }
}

cyclic type CallbackNode {
    pub field value: Int;
    pub field get: () -> Int;
    pub field next: CallbackNode;
}

fn make_node(v: Int, next: Node) -> Node {
    Node { value: v, next: next }
}

fn sum_steps(n: Node, steps: Nat) -> Int {
    match steps {
        Nat.Zero {} => 0,
        Nat.Succ { previous: let k } => n.value + sum_steps(n.next, k),
    }
}

fn step_count() -> Nat {
    let one = Nat.Succ { previous: Nat.Zero {} };
    let two = Nat.Succ { previous: one };
    let three = Nat.Succ { previous: two };
    Nat.Succ { previous: three }
}

static two_node_ring: Node = rec {
    let a = Node { value: 1, next: b };
    let b = make_node(2, a);
    a
};

static self_loop: Node = rec {
    let single = Node { value: 7, next: single };
    single
};

static three_node_sum: Int = rec {
    let n0 = Node { value: 10, next: n1 };
    let n1 = Node { value: 20, next: n2 };
    let n2 = Node { value: 12, next: n0 };
    sum_steps(n0, step_count())
};

static closure_cycle: Int = {
    let root = rec {
        let get_val: () -> Int = () => cell.value;
        let cell = CallbackNode { value: 21, get: get_val, next: cell };
        cell
    };
    root.get() + root.next.get()
};

static case_ring_weight: Int = {
    let g: Graph = rec {
        let x = Graph.Link { weight: 30, next: y };
        let y = Graph.Link { weight: 12, next: x };
        x
    };
    match g {
        Graph.Tip {} => 0,
        Graph.Link { weight: let w, next: let nxt } => match nxt {
            Graph.Tip {} => w,
            Graph.Link { weight: let w2, next: _ } => w + w2,
        },
    }
};

static local_reclaim_sum: Int = {
    let out = {
        let local_ring = rec {
            let a = Node { value: 19, next: b };
            let b = Node { value: 23, next: a };
            a
        };
        local_ring.value + local_ring.next.value
    };
    out
};

type Tree {
    cases {
        Leaf { pub field value: Int; }
        Fork { pub field branch: Bool -> Tree; }
    }
}

fn follow(tree: Tree, turn: Bool) -> Int {
    match tree {
        Tree.Leaf { value: let x } => x,
        Tree.Fork { branch: let next } => follow(tree, turn),
    }
}

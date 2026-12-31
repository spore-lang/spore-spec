type Tree {
    cases {
        Leaf { pub field value: Int; }
        Fork { pub field branch: Bool -> Tree; }
    }
}

fn visit(tree: Tree, use: Int -> Int) -> Int { choose(use, true, tree) }

fn choose(use: Int -> Int, turn: Bool, tree: Tree) -> Int {
    match tree {
        Tree.Leaf { value: let x } => use(x),
        Tree.Fork { branch: let next } => visit(next(turn), y => use(y)),
    }
}

fn proof(x: Int, y: Int) -> (
    visit(Tree.Fork { branch: (b: Bool) => match b {
        Bool.True {} => Tree.Leaf { value: x },
        Bool.False {} => Tree.Leaf { value: y },
    } }, t => t) ~= x
) {
    refl(x)
}

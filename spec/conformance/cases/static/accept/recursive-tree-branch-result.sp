type Tree {
    cases {
        Leaf { pub field value: Int; }
        Fork { pub field branch: Bool -> Tree; }
    }
}

fn follow(tree: Tree, turn: Bool) -> Int {
    match tree {
        Tree.Leaf { value: let x } => x,
        Tree.Fork { branch: let next } => follow(next(turn), turn),
    }
}

fn proof(x: Int, y: Int) -> (
    follow(Tree.Fork { branch: (b: Bool) => match b {
        Bool.True {} => Tree.Leaf { value: x },
        Bool.False {} => Tree.Leaf { value: y },
    } }, true) ~= x
) {
    refl(x)
}

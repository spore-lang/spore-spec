type Tree {
    cases {
        Leaf;
        Fork { pub field children: List[Tree]; }
        Branch { pub field child: Int -> Tree; }
    }
}
type Forest { pub field roots: List[Tree]; }

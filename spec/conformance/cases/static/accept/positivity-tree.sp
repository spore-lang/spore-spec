type Tree {
    cases {
        case Leaf;
        case Fork { pub field children: List[Tree]; }
        case Branch { pub field child: Int -> Tree; }
    }
}
type Forest { pub field roots: List[Tree]; }

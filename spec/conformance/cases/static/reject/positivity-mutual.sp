type A { pub field children: List[B]; }
type B { cases { case Stop; case Next { pub field run: A -> Int; } } }

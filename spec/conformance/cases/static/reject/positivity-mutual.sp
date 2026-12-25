type A { pub field children: List[B]; }
type B { cases { Stop; Next { pub field run: A -> Int; } } }

type Radix { pub field radix: Int = 10; }
type Digit <: Radix { pub field n: Int; refines n; }

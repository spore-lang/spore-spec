type A: Abstract { static name: Str = "A"; }
type B: Abstract { cases { case C; } }
type Point { field x: Int; }
type Family: Nat -> Type { cases { case Zero[n: Nat] <: Family[n]; } }

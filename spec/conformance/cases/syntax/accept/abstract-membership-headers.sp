# The grammar preserves these targets. Only the universe header passes static checking.
type Abstract { pub field name: Str; }
type A: Abstract { pub static name: Str = "A"; }
type B: Abstract { cases { case C; } }
type Point: Type@<0> { field x: Int; }
type Family: Int -> Type;

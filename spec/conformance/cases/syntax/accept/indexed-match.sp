fn head[A,n: Nat](x: Vec[A,Nat.Succ { previous: n }]) -> A { match x { Vec.Cons[A,n] { head: let head, ... } => head } }

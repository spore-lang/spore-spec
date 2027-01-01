fn first[A: Type@<0>, B: Type@<0>](x: A, y: B) -> A { x }
fn flip[A: Type@<0>, B: Type@<0>](x: A, y: B) -> B { first[B, A](y, x) }

fn law(x: Int) -> (flip(true, x) ~= first(x, false)) { refl(x) }

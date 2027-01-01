fn keep[A: Type@<0>](x: A) -> A { x }
fn run[B: Type@<0>](f: B -> B, x: B) -> B { f(x) }

fn law(x: Int) -> (run(keep[Int], x) ~= x) { refl(x) }

fn first[A: Type@<0>, B: Type@<0>](x: A, y: B) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }

fn wrong(xs: List[Int]) { first(xs, empty()) }

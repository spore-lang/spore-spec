fn keep[A: Type@<0>](x: A) -> A { x }
fn empty[A: Type@<0>]() -> List[A] { [] }
fn first[A: Type@<0>](x: A, y: A) -> A { x }

fn later(xs: List[Int]) { first([], keep(xs)) }
fn earlier(xs: List[Int]) { first(keep(xs), []) }
fn output() -> List[Int] { keep([]) }
fn twice() -> List[Int] { first([], []) }
fn annotated() -> List[Int] { keep[List[Int]]([]) }
fn same() -> (empty[Int]() ~= []) { refl([]) }
fn inner() -> Id[List[Int], empty[Int](), []] { refl([]) }
fn nested() -> List[Int] { keep[List[Int]](keep([])) }

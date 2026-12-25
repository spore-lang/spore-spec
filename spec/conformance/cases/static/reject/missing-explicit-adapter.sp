type Sequence[A: Type] { pub field items: List[A]; }
fn wrap[A: Type](xs: List[A]) -> Sequence[A] { Sequence[A] { items: xs } }
static xs: List[Int] = [1];
static wrong: Sequence[Int] = xs;

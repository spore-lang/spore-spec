static F: [X: Type] -> Type = [X] => List[X];
static K: [X: Type] -> Type = [X] => Int;
fn keep(xs: List[Int]) -> List[Int] {
    let ys: F[_] = xs;
    ys
}
static one: K[Bool] = 1;

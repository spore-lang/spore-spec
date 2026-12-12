fn HeadResult(xs: List[Int]) -> Type@<0> {
    match xs { List[Int].Empty {} => Unit, List[Int].Item { ... } => Int }
}
fn bad_head(xs: List[Int]) -> HeadResult(xs) {
    List.inductor[Int](HeadResult, (), (x, tail, ih) => ih, xs)
}

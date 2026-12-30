fn reset(xs: List[Int], spare: List[Int]) -> List[Int] {
    match xs {
        List[Int].Empty {} => spare,
        List[Int].Item { value: let x, rest: let tail } => reset([x], tail),
    }
}

fn down[A: Type@<0>](xs: List[Int], n: Int, v: A) -> Int {
    match xs {
        List[Int].Empty {} => n,
        List[Int].Item { value: let x, rest: let tail } => down[n ~= n](tail, x, refl(x)),
    }
}

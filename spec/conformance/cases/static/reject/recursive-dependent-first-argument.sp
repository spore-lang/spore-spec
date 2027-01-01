fn latest(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(tail, x),
    }
}

fn@<u, v> deliver[
    B: Int -> Type@<u>,
    C: (i: Int, x: B(i)) -> Type@<v>,
](
    xs: List[Int], seed: Int,
    p: B(latest(xs, seed)),
    k: (i: Int, x: B(i)) -> C(i, x),
) -> C(latest(xs, seed), p) {
    match xs {
        List[Int].Empty {} => k(0, p),
        List[Int].Item { value: let x, rest: let tail } => deliver[B, C](tail, x, p, k),
    }
}

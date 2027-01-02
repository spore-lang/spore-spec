fn@<u, v, w> fold[
    B: Int -> Type@<u>,
    C: Int -> Type@<v>,
    W: (i: Int, a: B(i), y: C(i)) -> Type@<w>,
](
    xs: List[Int], n: Int, p: B(n),
    change: (i: Int, a: B(i)) -> B(i),
    prove: (i: Int, a: B(i), y: C(i)) -> W(i, a, y),
    step: (i: Int, a: B(i), y: C(i), d: W(i, a, y)) -> C(i),
    k: (i: Int, a: B(i)) -> C(i),
) -> C(n) {
    match xs {
        List[Int].Empty {} => k(n, p),
        List[Int].Item { rest: let tail, ... } => {
            let y = fold[B, C, W](tail, n, change(n, p), change, prove, step, k);
            step(n, p, y, prove(n, change(n, p), y))
        },
    }
}

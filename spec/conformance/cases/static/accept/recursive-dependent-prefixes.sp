fn latest(xs: List[Int], seed: Int) -> Int {
    match xs {
        List[Int].Empty {} => seed,
        List[Int].Item { value: let x, rest: let tail } => latest(tail, x),
    }
}

fn@<u, v> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, x: B(i)) -> Type@<u>,
    E: (i: Int, x: B(i), y: D(i, x)) -> Type@<v + 1>,
    C: (i: Int, x: B(i), y: D(i, x), z: E(i, x, y)) -> Type@<u \/ v>,
](
    xs: List[Int], seed: Int,
    p: B(latest(xs, seed)),
    q: D(latest(xs, seed), p),
    r: E(latest(xs, seed), p, q),
    k: (i: Int, x: B(i), y: D(i, x), z: E(i, x, y)) -> C(i, x, y, z),
) -> C(latest(xs, seed), p, q, r) {
    match xs {
        List[Int].Empty {} => k(seed, p, q, r),
        List[Int].Item { value: let x, rest: let tail } => deliver[B, D, E, C](tail, x, p, q, r, k),
    }
}

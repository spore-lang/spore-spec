module values {
    open fn go(xs: List[Int], seed: Int) -> Int {
        match xs {
            List[Int].Empty {} => seed,
            List[Int].Item { value: let x, rest: let tail } => go(tail, x),
        }
    }
    pub open fn latest(xs: List[Int], seed: Int) -> Int { go(xs, seed) }
}

fn even(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Empty {} => true,
        List[Int].Item { rest: let tail, ... } => match even(tail) {
            Bool.True {} => false,
            _ => true,
        },
    }
}

fn nonzero(x: Int) -> Bool {
    match x {
        0 => false,
        _ => true,
    }
}

fn@<u, v, w, z> deliver[
    B: Int -> Type@<u>,
    D: (i: Int, a: B(i)) -> Type@<v>,
    E: (i: Int, a: B(i), b: D(i, a)) -> Type@<w>,
    C: (i: Int, a: B(i)) -> Type@<z>,
](
    xs: List[Int], seed: Int,
    p: B(values.latest(xs, seed)),
    q: D(values.latest(xs, seed), p),
    r: E(values.latest(xs, seed), p, q),
    next: (i: Int, a: B(i), b: D(i, a)) -> D(i, a),
    carry: (i: Int, a: B(i), b: D(i, a), c: E(i, a, b)) -> E(i, a, next(i, a, b)),
    k: (i: Int, a: B(i), b: D(i, a), c: E(i, a, b)) -> C(i, a),
) -> C(values.latest(xs, seed), p) {
    match xs {
        List[Int].Item { value: let v, rest: let rest } when even(rest) => match rest {
            List[Int].Item { value: let y, rest: let end } when nonzero(y) =>
                deliver[B, D, E, C](
                    end, y, p, next(values.latest(end, y), p, q),
                    carry(values.latest(end, y), p, q, r),
                    next, carry, k,
                ),
            _ => k(values.latest(rest, v), p, q, r),
        },
        List[Int].Empty {} => k(seed, p, q, r),
        List[Int].Item { value: let x, rest: let tail } =>
            deliver[B, D, (i, a, b) => E(i, a, next(i, a, b)), C](
                tail, x, p, q, carry(values.latest(tail, x), p, q, r),
                next,
                (i, a, b, c) => carry(i, a, next(i, a, b), c),
                (i, a, b, c) => k(i, a, next(i, a, b), c),
            ),
    }
}

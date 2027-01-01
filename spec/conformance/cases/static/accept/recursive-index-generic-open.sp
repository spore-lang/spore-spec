module values {
    pub open fn latest[A: Type@<0>](xs: List[A], seed: A) -> A {
        match xs {
            List[A].Empty {} => seed,
            List[A].Item { value: let x, rest: let tail } => latest[A](tail, x),
        }
    }
}

fn@<u> deliver[C: Int -> Type@<u>](
    xs: List[Int], seed: Int, k: (i: Int) -> C(i),
) -> C(values.latest(xs, seed)) {
    match xs {
        List[Int].Empty {} => k(seed),
        List[Int].Item { value: let x, rest: let tail } => deliver[C](tail, x, k),
    }
}

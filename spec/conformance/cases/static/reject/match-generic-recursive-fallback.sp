module values {
    pub open fn latest[A: Type@<0>](xs: List[A], seed: A) -> A {
        match xs {
            List[A].Empty {} => seed,
            List[A].Item { value: let x, rest: let tail } => latest(tail, x),
        }
    }
}

fn test(bs: List[Bool], xs: List[Int]) -> Int {
    match bs {
        _ when values.latest(bs, false) => values.latest[Int](xs, 0),
        _ => 0,
    }
}

fn law(x: Int) -> (test([false], [x]) ~= x) { refl(x) }

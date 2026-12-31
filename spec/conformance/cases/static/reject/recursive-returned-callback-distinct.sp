fn higher(xs: List[Int], step: (Int -> Int) -> (Int -> Int)) -> (Int -> Int) {
    match xs {
        List[Int].Empty {} => (z: Int) => z,
        List[Int].Item { value: let x, rest: let tail } => {
            let prior = higher(tail, step);
            let value = step(prior)(x);
            (y: Int) => value
        },
    }
}

fn proof(x: Int, y: Int) -> (higher([x, y], (f: Int -> Int) => f)(0) ~= x) { refl(x) }

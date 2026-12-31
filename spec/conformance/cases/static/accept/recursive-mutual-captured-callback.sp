fn loop(xs: List[Int], f: Int -> Int) -> List[Int] { walk(xs, f) }

fn walk(xs: List[Int], f: Int -> Int) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { value: let x, rest: let tail } =>
            List[Int].Item { value: f(x), rest: loop(tail, (y: Int) => x) },
    }
}

fn proof(x: Int, y: Int) -> (loop([x, y, x], (z: Int) => z) ~= [x, x, y]) { refl([x, x, y]) }

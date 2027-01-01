fn keep(n: Int) -> Int { n }
fn enabled(b: Bool) -> Bool { b }

fn choose(xs: List[Int], b: Bool) -> Int {
    match xs {
        List[Int].Item { value: let x, rest: let tail }
            when (enabled(b), List[Int].Item { value: let y, ... } = tail, enabled(b)) => keep(y),
        _ => keep(0),
    }
}

fn@<u> check[C: Int -> Type@<u>](
    xs: List[Int], b: Bool, k: (n: Int) -> C(n),
) -> C(choose(xs, b)) {
    k(match xs {
        List[Int].Item { value: let head, rest: let rest }
            when (b, List[Int].Item { value: let next, ... } = rest, false) => next,
        _ => 0,
    })
}

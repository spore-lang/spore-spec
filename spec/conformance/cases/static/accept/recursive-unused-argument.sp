fn even(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Empty {} => true,
        List[Int].Item { rest: let tail, ... } => match even(tail) {
            Bool.True {} => false,
            _ => true,
        },
    }
}

fn always(b: Bool) -> Int { 7 }

fn expose(xs: List[Int]) -> Int { always(even(xs)) }

fn@<u> check[C: Int -> Type@<u>](xs: List[Int], k: (x: Int) -> C(x)) -> C(expose(xs)) {
    k(7)
}

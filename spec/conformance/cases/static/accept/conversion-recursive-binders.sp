fn wrap(x: Int) -> List[Int] { [x] }

fn rotate(xs: List[Int], current: Int, last: Int) -> Int {
    match xs {
        List[Int].Empty {} => current,
        List[Int].Item { value: let value, rest: let tail }
            when (List[Int].Item { value: let v, ... } = wrap(value)) => rotate(tail, last, v),
        _ => current,
    }
}

fn twice(xs: List[Int], current: Int, last: Int) -> Int {
    match xs {
        List[Int].Empty {} => current,
        List[Int].Item { value: let head, rest: let rest }
            when (List[Int].Item { value: let first, ... } = wrap(head)) => match rest {
                List[Int].Empty {} => last,
                List[Int].Item { value: let next, rest: let tail }
                    when (List[Int].Item { value: let second, ... } = wrap(next)) =>
                        rotate(tail, first, second),
                _ => last,
            },
        _ => current,
    }
}

fn unfolding(xs: List[Int], current: Int, last: Int) -> (
    rotate(xs, current, last)
    ~= twice(xs, current, last)
) {
    refl(rotate(xs, current, last))
}

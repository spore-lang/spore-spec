fn pick(xs: List[Int], enabled: Bool) -> Int {
    match xs {
        List[Int].Item { value: let n, ... } when (enabled) => n,
        _ => 0,
    }
}

fn mark(n: Int) -> Int {
    match n {
        7 => 7,
        _ => n,
    }
}

fn proof(xs: List[Int], enabled: Bool) -> (mark(pick(xs, enabled)) ~= mark(pick(xs, enabled))) {
    match xs {
        List[Int].Item { ... } => refl(mark(pick(xs, enabled))),
        List[Int].Empty {} => refl(0),
    }
}

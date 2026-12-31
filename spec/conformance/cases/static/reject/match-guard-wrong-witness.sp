fn pick(xs: List[Int], ok: Bool, d: Int) -> Int {
    match xs {
        List[Int].Item { value: 0, rest: List[Int].Item { value: let first, rest: let tail } }
            when (ok, List[Int].Item { value: let next, rest: _ } = tail) => next,
        List[Int].Item { value: let x, rest: _ } when ok => x,
        _ => d,
    }
}

fn proof(x: Int, y: Int) -> (pick([0, x, y], true, x) ~= y) { refl(x) }

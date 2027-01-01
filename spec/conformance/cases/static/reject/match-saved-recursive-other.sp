fn last(xs: List[Int]) -> List[Int] {
    match xs {
        List[Int].Empty {} => [],
        List[Int].Item { value: let x, rest: let tail } => match tail {
            List[Int].Empty {} => [x],
            _ => last(tail),
        },
    }
}

fn@<u> select[C: List[Int] -> Type@<u>](
    xs: List[Int], ys: List[Int], enabled: Bool, k: (zs: List[Int]) -> C(zs),
) -> C(last(xs)) {
    let saved = last(ys);
    match enabled {
        Bool.True {} when (List[Int].Item { value: let x, rest: let tail } = saved) =>
            k(List[Int].Item { value: x, rest: tail }),
        _ => k(last(xs)),
    }
}

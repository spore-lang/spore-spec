fn any(xs: List[Int]) -> Bool {
    match xs {
        List[Int].Empty {} => false,
        _ => true,
    }
}

fn alias(xs: List[Int]) -> Bool { any(xs) }

fn number(b: Bool) -> Int {
    if b { 1 } else { 0 }
}

fn@<u> proof[C: Int -> Type@<u>](
    xs: List[Int], ys: List[Int], k: (i: Int) -> C(i),
) -> C(number(any(xs))) {
    match xs {
        _ when alias(ys) => k(1),
        _ => k(number(any(xs))),
    }
}

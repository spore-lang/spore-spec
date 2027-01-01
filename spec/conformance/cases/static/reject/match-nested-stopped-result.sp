fn keep(n: Int) -> Int { n }
fn swap(b: Bool) -> Bool { if b { false } else { true } }
fn choose(a: Bool, b: Bool, n: Int, m: Int) -> Int {
    if a { if swap(b) { keep(n) } else { m } } else { keep(m) }
}

fn@<u> check[C: Int -> Type@<u>](
    a: Bool, b: Bool, n: Int, m: Int, k: (x: Int) -> C(x),
) -> C(choose(a, b, n, m)) {
    k(if a { if swap(b) { m } else { keep(m) } } else { m })
}

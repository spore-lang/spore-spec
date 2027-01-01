fn keep(n: Int) -> Int { n }
fn enabled(b: Bool) -> Bool { b }

fn choose(b: Bool, n: Int, m: Int) -> Int {
    match n {
        let x when (enabled(b), enabled(b)) => keep(x),
        _ => keep(m),
    }
}

fn@<u> check[C: Int -> Type@<u>](
    b: Bool, n: Int, m: Int, k: (x: Int) -> C(x),
) -> C(choose(b, n, m)) {
    k(match n {
        let chosen when (b, b) => chosen,
        _ => m,
    })
}

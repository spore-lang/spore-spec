fn index(i: Int) -> Int { match i { 0 => 0, _ => 1, } }

fn@<u> choose[C: Int -> Type@<u>](a: Int, k: (i: Int) -> C(i)) -> C(index(a)) {
    match index(a) {
        1 => k(1),
        _ => k(0),
    }
}

fn index(i: Int) -> Int { match i { 0 => 0, _ => 1, } }

fn@<u> choose[C: Int -> Type@<u>](k: (i: Int) -> C(i)) -> C(index(0)) {
    match index(0) {
        1 => k(1),
        _ => k(1),
    }
}

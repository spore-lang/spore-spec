fn index(i: Int) -> Int { match i { 0 => 0, _ => 1, } }

fn shift(i: Int) -> Int { match i { 1 => 3, _ => 5, } }

fn@<u> choose[C: Int -> Type@<u>](k: (i: Int) -> C(i)) -> C(shift(index(0))) {
    match index(0) {
        1 => k(3),
        _ => k(5),
    }
}

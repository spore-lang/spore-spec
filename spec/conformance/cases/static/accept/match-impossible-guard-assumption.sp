fn valid(i: Int) -> Bool { match i { 0 => false, _ => true, } }

fn@<u> choose[C: Bool -> Type@<u>](k: (b: Bool) -> C(b)) -> C(valid(0)) {
    match 0 {
        _ when valid(0) => match 1 {
            2 => k(true),
            _ => k(false),
        },
        _ => k(false),
    }
}

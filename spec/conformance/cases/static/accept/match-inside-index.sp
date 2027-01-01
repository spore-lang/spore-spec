fn flip(b: Bool) -> Bool {
    if b { false } else { true }
}

fn@<u> choose[C: Bool -> Type@<u>](b: Bool, k: (x: Bool) -> C(x)) -> C(flip(b)) {
    k(if b { false } else { true })
}

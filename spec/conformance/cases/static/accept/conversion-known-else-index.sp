fn valid(i: Int) -> Bool { match i { 0 => false, _ => true, } }

fn@<u> choose[C: Bool -> Type@<u>](k: (b: Bool) -> C(b)) -> C(valid(1)) {
    if valid(1) { k(true) } else { k(false) }
}

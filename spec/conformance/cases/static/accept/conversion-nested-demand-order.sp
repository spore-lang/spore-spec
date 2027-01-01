module nested {
    open fn yes(b: Bool) -> Bool { true }
    open fn negate(b: Bool) -> Bool { if b { false } else { yes(b) } }
    open fn retain(x: Bool) -> Bool { x }
    pub open fn through(b: Bool) -> Bool { retain(negate(b)) }
}

fn@<u> check[C: Bool -> Type@<u>](b: Bool, k: (x: Bool) -> C(x)) -> C(nested.through(b)) {
    if b { k(false) } else { k(true) }
}

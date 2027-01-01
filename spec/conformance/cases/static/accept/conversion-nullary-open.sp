module choice {
    open fn flag() -> Bool { true }
    pub open fn enabled() -> Bool { flag() }
}

fn@<u> prove[C: Bool -> Type@<u>](k: (i: Bool) -> C(i)) -> C(choice.enabled()) {
    k(true)
}

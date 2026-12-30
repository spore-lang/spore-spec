fn choose(n: Int) -> Int {
    match n {
        0 => 42,
        2 => 15,
        _ => n,
    }
}

fn proof(x: Int) -> (choose(x) ~= choose(x)) {
    match x {
        0 when false => refl(42),
        2 => refl(15),
        let rest => refl(rest),
    }
}

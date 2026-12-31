fn pick(flag: Bool, x: Int) -> Int { x }

fn proof(flag: Bool, x: Int, y: Int) -> (pick(flag, x) ~= x) {
    match flag {
        _ => refl(x),
        Bool.True {} => refl(y),
    }
}

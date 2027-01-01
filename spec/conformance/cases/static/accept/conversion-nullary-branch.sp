fn flag() -> Bool { true }
fn select() -> Int { if flag() { 13 } else { 7 } }
fn proof() -> (select() ~= 13) { refl(13) }

fn reject(a: Bool, p: holds(a) -> Empty) -> Int { 0 }
fn bad(a: Bool, b: Bool) -> Int {
    if h: (a, b) { 1 } else { reject(a, h) }
}

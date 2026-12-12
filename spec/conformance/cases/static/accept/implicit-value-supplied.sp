type Tagged[b: Bool] { pub field value: Bool; }
fn index[b: Bool](x: Tagged[b]) -> Bool { b }
fn check(flag: Bool, t: Tagged[flag]) -> Bool {
    let inferred = index(t);
    let requested = index[_](t);
    index[flag](t)
}

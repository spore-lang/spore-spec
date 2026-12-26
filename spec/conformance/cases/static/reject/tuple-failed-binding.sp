type Box { pub field value: Int; }
fn bad(b: Box, flag: Bool) -> Int {
    if (Box { value: let n } = b, flag) { n } else { n }
}

type Box { pub field value: Int; }
fn bad(box: Box, flag: Bool) -> Int {
    if h: (Box { value: let n } = box, flag) { n } else { n }
}

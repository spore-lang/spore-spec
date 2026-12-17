type Box { pub field value: Int; }
fn bad(b: Box) -> Int {
    if (Box { value: let n } = b, n > 0) { n } else { n }
}

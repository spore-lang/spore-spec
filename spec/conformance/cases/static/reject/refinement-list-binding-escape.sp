type Box { pub field value: Int; }
fn bad(box: Box) -> Int {
    if h: (Box { value: let n } = box, n > 0) { n } else { n }
}

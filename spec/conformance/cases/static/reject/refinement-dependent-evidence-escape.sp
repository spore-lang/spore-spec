type Box { pub field value: Int; }
fn unrelated(b: Box, n: Int, ok: holds(Box { value: let n } = b, n > 0)) -> holds(n > 0) { _ }

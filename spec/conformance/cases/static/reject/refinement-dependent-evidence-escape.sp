type Box { pub field value: Int; }
fn unrelated(b: Box, n: Int, ok: when (Box { value: let n } = b, n > 0)) -> when (n > 0) { _ }

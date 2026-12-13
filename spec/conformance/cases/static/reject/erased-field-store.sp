type Box { field value: Int; }
fn bad(erased n: Int) -> Box { Box { value: n } }

static WithPayload = Refined[Int, x => Int];
fn missing(x: Int, payload: Int) -> WithPayload { x }

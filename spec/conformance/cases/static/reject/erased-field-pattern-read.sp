static Witness = Refined[Int, x => Int];
fn bad(w: Witness) -> Int { match w { Witness { value: _, valid: let n } => n } }

static Witness = Refined[Int, x => Int];
fn bad(w: Witness) -> Int { w.valid }

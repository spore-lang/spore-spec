static Affirmative = Bool when (Bool.True {} = self);
fn wrong(x: Affirmative) -> Int { if x { 1 } else { 0 } }

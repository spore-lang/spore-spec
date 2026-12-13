fn R(b: Bool) -> Type@<0> { if b { Int } else { Unit } }

fn plain(b: Bool) -> R(b) { if b { 1 } else { () } }
fn named(b: Bool) -> R(b) { if h: b { let yes = h; 1 } else { let no = h; () } }
fn arms(b: Bool) -> R(b) { match b { Bool.True {} => 1, Bool.False {} => () } }

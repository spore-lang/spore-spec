type Switch { cases { case On; case Off; } }
fn choose(s: Switch) -> Int { if s { 1 } else { 0 } }

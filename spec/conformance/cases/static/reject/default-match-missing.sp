type Switch { cases { On; Off; } }
fn choose(s: Switch) -> Int { if s { 1 } else { 0 } }

type Switch { cases { pub case On; pub case Off; } }
fn choose(s: Switch) -> Int { if s { 1 } else { 0 } }

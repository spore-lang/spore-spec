type Flag { as (() -> Bool) = () => true; }
fn wrong(flag: Flag) -> Int { if flag { 1 } else { 0 } }

static Small = Int when self < 2;
fn missing(x: Small) -> Int { match x { 0 => 0, 1 => 1 } }

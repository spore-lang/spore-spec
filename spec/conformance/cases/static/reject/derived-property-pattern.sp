type Box { pub field x: Int; pub property size: Int = self.x; }
fn extract(b: Box) -> Int {
    match b { Box { size: let n, ... } => n }
}

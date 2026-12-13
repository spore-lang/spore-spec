type Box {
    pub field value: Int;
    pub fn add(x: Box, y: Box) -> Int { x.value + y.value }
}
fn sum(x: Box, y: Box) -> Int { x + y }

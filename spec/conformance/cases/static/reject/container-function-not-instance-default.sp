type Box {
    pub field transform: Int -> Int;
    pub fn transform(value: Int) -> Int { value }
}
static wrong: Box = Box {};

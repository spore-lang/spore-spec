type Left {
    pub fn other(x: Left) -> Right { Right {} }
}
type Right {
    pub fn other(x: Right) -> Left { Left {} }
}
static round_trip: Left = Right.other(Left.other(Left {}));

type Left;
fn Left.other(x: Left) -> Right { Right {} }

type Right;
fn Right.other(x: Right) -> Left { Left {} }

static round_trip: Left = Right.other(Left.other(Left {}));

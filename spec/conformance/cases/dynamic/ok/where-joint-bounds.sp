type Left { pub field x: Int; }
type Right { pub field y: Int; }
type Pair where Pair <: Left, Pair <: Right;
type Wrapped { pub field pair: Pair; as super = pair; }

type Forward[T <: Left] where T <: Right {
    pub fn read(value: T) -> Int { value.x * 10 + value.y }
}
type Reverse[T <: Right] where T <: Left {
    pub fn read(value: T) -> Int { value.x * 10 + value.y }
}

static item = Wrapped { pair: Pair { x: 1, y: 2 } };
static forward = Forward[Wrapped].read(item);
static reverse = Reverse[Wrapped].read(item);

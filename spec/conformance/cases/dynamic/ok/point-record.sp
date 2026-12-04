type Point {
    pub field x: Int;
    pub field y: Int;
}

static origin: Point = Point { x: 0, y: 0 };
static shifted: Point = Point { x: origin.x + 1, y: origin.y + 2 };

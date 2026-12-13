type HasArea { pub field area: Int; }

type Rectangle <: HasArea {
    pub field width: Int;
    pub field height: Int;
    pub property area: Int = width * height;
}

type Square <: Rectangle where Square <: HasArea {
    pub field side: Int;
    pub property width: Int = side;
    pub property height: Int = side;
}

static square = Square { side: 3 };
static rectangle: Rectangle = square;
static direct: HasArea = square;
static via_rectangle: HasArea = rectangle;
static inherited = square.area;
static direct_area = direct.area;
static via_area = via_rectangle.area;

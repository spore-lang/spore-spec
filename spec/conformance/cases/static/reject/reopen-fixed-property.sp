type HasArea { pub field area: Int; }
type Rectangle <: HasArea {
    pub field width: Int;
    pub field height: Int;
    pub property area: Int = width * height;
}
type Mid <: Rectangle;
type Bad where Bad <: Mid { pub field area: Int = 0; }

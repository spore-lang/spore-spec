type HasArea { pub field area: Int; }
type Rectangle <: HasArea {
    pub field width: Int;
    pub field height: Int;
    pub property area: Int = self.width * self.height;
}
type Mid <: Rectangle;
type Bad where Bad <: Mid { pub field area: Int = 0; }

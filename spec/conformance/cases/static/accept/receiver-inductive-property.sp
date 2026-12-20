type HasTag { pub field tag: Int; }
type Shape <: HasTag {
    cases {
        case Circle;
        case Square;
    }
    pub property tag: Int = match self { Shape.Circle {} => 0, Shape.Square {} => 1 };
    as type: Type@<0> = match self { Shape.Circle {} => Int, Shape.Square {} => Str };
}

type Parent { pub field value: Int; }
type Child <: Parent {
    as Parent = Parent { value: 0 };
}
static wrong: Parent = Child { value: 42 } as Parent;

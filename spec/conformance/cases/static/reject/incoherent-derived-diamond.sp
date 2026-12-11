type Root { pub field value: Int; }
type Left <: Root { pub property value: Int = 0; }
type Right <: Root { pub property value: Int = 1; }
type Bad where Bad <: Left, Bad <: Right;

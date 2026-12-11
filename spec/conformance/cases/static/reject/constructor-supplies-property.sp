type Sized { pub field size: Int; }
type Empty <: Sized { pub property size: Int = 0; }
static invalid = Empty { size: 0 };

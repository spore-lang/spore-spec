type Label { pub field n: Int = 0; }
type One <: Label { pub field n: Int = 1; }

type X where X: Label, X: One { pub static n: Int = 7; }
type Y: One;
Y: Label;

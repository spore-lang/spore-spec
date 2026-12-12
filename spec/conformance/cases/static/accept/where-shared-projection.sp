type Label { pub field n: Int = 0; }
type Left <: Label;
type Right <: Label;
type Both where Both <: Left, Both <: Right;
type X { pub static label: Both = Both { n: 7 }; }
X.label: Label;

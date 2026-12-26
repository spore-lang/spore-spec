type Base;
type Rich <: Base { pub field y: Int; }
type F[m: Base] where m: Rich;
static wrong = F[Base {}];

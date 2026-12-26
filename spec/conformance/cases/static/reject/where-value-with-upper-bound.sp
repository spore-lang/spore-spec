type Base;
type Rich <: Base;
type F[m] where m: Base, m <: Rich;

type Base;
type Pair[T: Type, U: Type] where Pair[U, T] <: Base;

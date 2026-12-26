type Base[T: Type];
type Derived[T: Type] <: Base[T];
type Need[T: Type, U] where U <: Base[T];
static wrong = Need[Int, Derived[Str]];

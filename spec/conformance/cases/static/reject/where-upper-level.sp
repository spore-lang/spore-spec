type Base;
type Rich <: Base;
type F[T: Type@<1>] where T <: Base;
static wrong = F[Rich];

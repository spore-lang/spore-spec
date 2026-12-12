type Base;
type Family[T: Type] {
    cases { case Item where T <: Base; }
}

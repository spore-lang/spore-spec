type Base;
type Family[T: Type] {
    cases { Item where T <: Base; }
}

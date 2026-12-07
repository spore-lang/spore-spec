type Base;
type Family[T: Type] {
    cases { pub case Item where T <: Base; }
}

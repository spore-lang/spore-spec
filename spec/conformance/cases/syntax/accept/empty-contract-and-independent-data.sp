type Unit {}
type ComplexUnit {
    pub static contract: Unit = Unit {};
    field real: Int;
    field imaginary: Int;
}
static z: ComplexUnit = ComplexUnit { real: 1, imaginary: 2 };
static item: Unit = ComplexUnit.contract;

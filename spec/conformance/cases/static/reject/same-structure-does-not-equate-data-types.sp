type Unit {}
type ComplexUnit {
    pub static contract: Unit = Unit {};
    field real: Int;
    field imaginary: Int;
}
type TextUnit {
    pub static contract: Unit = Unit {};
    field text: Str;
}
static wrong: ComplexUnit = TextUnit { text: "hi" };

type Unit {} type ComplexUnit: Unit { field real: Int; field imaginary: Int; } type TextUnit: Unit { field text: Str; } static wrong: ComplexUnit = TextUnit { text: "hi" };

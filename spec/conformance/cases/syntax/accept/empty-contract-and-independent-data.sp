type Unit {} type ComplexUnit: Unit { field real: Int; field imaginary: Int; } static z: ComplexUnit = ComplexUnit { real: 1, imaginary: 2 }; static item: Unit = ComplexUnit;

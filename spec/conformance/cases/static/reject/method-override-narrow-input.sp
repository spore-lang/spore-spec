type Input;
type Narrow <: Input;

type Base { pub method run(value: Input) -> Int { 0 } }
type Child <: Base { pub method run(value: Narrow) -> Int { 1 } }

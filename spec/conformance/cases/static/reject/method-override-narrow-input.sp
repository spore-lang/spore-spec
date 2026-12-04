type Input;
type Narrow ;
impl Narrow <: Input;
type Base { pub method run(value: Input) -> Int { 0 } }
type Child { pub method run(value: Narrow) -> Int { 1 } }
impl Child <: Base;

type Input;
type Narrow <: Input;
type Action { pub field apply: Input -> Int; }
type Bad where Bad <: Action { pub method apply(x: Narrow) -> Int { 0 } }

type Inner { pub static value: Int = 42; }
type Outer { as type: Type@<0> = Inner; }
fn wrong(x: Outer) -> Int { x.value }

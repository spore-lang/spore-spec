type On[A: Type] { as type = A; }
type Element[m: On[Int]];
fn get[m: On[Str]](x: Element[m]) -> m { "" }

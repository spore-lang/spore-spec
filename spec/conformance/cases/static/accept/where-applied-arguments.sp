type On[A: Type] { as type = A; }
type Element[m: On[Int]];
type Family[A: Type] { pub static label: On[A] = On[A] {}; }
fn get[m: On[Int]](x: Element[m]) -> m { 0 }
static valid = Element[Family[Int].label];

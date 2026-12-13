fn zero() -> Int { 0 }
fn unit(u: Unit) -> Int { 1 }
fn pair(p: (: Int, : Int)) -> Int { p.0 - p.1 }
overload calc { zero; unit; pair; Int.add; }
static none = calc();
static single = calc(());
static packed = calc((7, 3));
static separate = calc(7, 3);

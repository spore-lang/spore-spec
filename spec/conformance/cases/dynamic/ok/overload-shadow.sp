import builtin;
overload combine { Int.add; Nat.plus; }
infixl:60 "++" = combine;

fn local() -> Int {
    overload combine { Int.subtract; }
    let outer = 7 ++ 3;
    outer + combine(7, 3)
}
fn add(x: Int, y: Int) -> Int { Int.subtract(x, y) }
static inner = local();
static outer = combine(7, 3);
static private_name = add(7, 3);
static qualified = builtin.add(7, 3);
static notation = 7 + 3;

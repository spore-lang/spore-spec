type Both {
    as (Int -> Int) = n => n;
    as (Str -> Str) = s => s;
}
type UserId { pub field value: Int; as Int = self.value; }
type OrderId { pub field value: Int; as Int = self.value; }

fn choose[A: Type](x: A, y: A) -> A { x }
static contextual = choose(UserId { value: 1 } as _, 2);
fn using_ids(u: UserId, o: OrderId) -> Int {
    let f: Int -> Int = Both {} as _;
    f(choose[Int](u as Int, o as _))
}

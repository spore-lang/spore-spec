type UserId { pub field value: Int; as Int = self.value; }
type OrderId { pub field value: Int; as Int = self.value; }

fn choose[A: Type](x: A, y: A) -> A { x }
static wrong = choose(UserId { value: 1 } as _, OrderId { value: 2 } as _);

type Monoid {
    pub field carrier: Type@<0>;
    pub field op: (carrier, carrier) -> carrier;
    as type = self.carrier;
    as fn = self.op;
}
type Element[m: Monoid] { pub field value: m; }
fn combine_elements[m: Monoid](x: Element[m], y: Element[m]) -> m {
    m(x.value, y.value)
}
static addition: Monoid = Monoid { carrier: Int, op: (x, y) => x + y };
static multiplication: Monoid = Monoid { carrier: Int, op: (x, y) => x * y };
static six: Element[addition] = Element[addition] { value: 6 };
static seven: Element[multiplication] = Element[multiplication] { value: 7 };
static inconsistent = combine_elements(six, seven);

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
static six: Element[addition] = Element[addition] { value: 6 };
static seven: Element[addition] = Element[addition] { value: 7 };
static inferred: Int = combine_elements(six, seven);
static supplied: Int = combine_elements[addition](six, seven);

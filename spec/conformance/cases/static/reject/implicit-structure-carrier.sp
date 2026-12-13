type Monoid {
    pub field carrier: Type@<0>;
    pub field op: (carrier, carrier) -> carrier;
    as type = self.carrier;
    as fn = self.op;
}
fn combine[m: Monoid](x: m, y: m) -> m { m(x, y) }
static addition: Monoid = Monoid { carrier: Int, op: (x, y) => x + y };
static multiplication: Monoid = Monoid { carrier: Int, op: (x, y) => x * y };
static sum: Int = combine[addition](6, 7);
static product: Int = combine[multiplication](6, 7);

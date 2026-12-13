type Monoid {
    pub field carrier: Type@<0>;
    pub field op: (carrier, carrier) -> carrier;
    as type = carrier;
    as fn = op;
}
fn combine[m: Monoid](x: m.carrier, y: m.carrier) -> m.carrier {
    m.op(x, y)
}
fn twice(m: Monoid, x: m.carrier) -> m.carrier { combine[m](x, x) }

type Monoid {
    pub field carrier: Type@<0>;
    pub field op: (carrier, carrier) -> carrier;
    as type = self.carrier;
    as fn = self.op;
}
fn combine[m: Monoid](x: m.carrier, y: m.carrier) -> m.carrier {
    m.op(x, y)
}

type Ops {
    pub field carrier: Type@<0>;
    pub field tag: Int;
    as type = carrier;
    as fn: Type@<0> -> Type@<0> = X => carrier;
}
fn read[m: Ops](x: m(Int)) -> Int { m.tag }
static first: Ops = Ops { carrier: Int, tag: 1 };
static missing: Int = read(0);

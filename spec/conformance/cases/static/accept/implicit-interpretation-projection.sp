type Ops {
    pub field carrier: Type@<0>;
    pub field tag: Int;
    as type = carrier;
    as fn: Type@<0> -> Type@<0> = X => carrier;
}
fn read[m: Ops](x: m(Int)) -> Int { m.tag }
fn via_type[m: Ops](x: m) -> Int { m.tag }
fn via_field[m: Ops](x: m.carrier) -> Int { m.tag }
static first: Ops = Ops { carrier: Int, tag: 1 };
static a: Int = read[first](0);
static b: Int = via_type[first](0);
static c: Int = via_field[first](0);

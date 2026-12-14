type Ops {
    pub field tag: Int;
    as fn: Type@<0> -> Type@<0> = X => List[X];
}
type Element[m: Ops] { pub field value: Int; }
fn read[m: Ops](xs: m(Element[m])) -> Int { m.tag }
static first: Ops = Ops { tag: 1 };
static xs: List[Element[first]] = [Element[first] { value: 0 }];
static inferred: Int = read(xs);

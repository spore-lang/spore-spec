type Monoid {
    pub field carrier: Type@<0>;
    pub field unit: carrier;
    pub field op: (carrier, carrier) -> carrier;
    as type = carrier;
    as fn = op;
}

type Nat {
    cases { case Zero; case Succ { pub field previous: Nat; } }
    pub fn add(x: Nat, y: Nat) -> Nat {
        match x {
            Nat.Zero {} => y,
            Nat.Succ { previous: let k } => Nat.Succ { previous: Nat.add(k, y) }
        }
    }
    pub fn multiply(x: Nat, y: Nat) -> Nat {
        match x {
            Nat.Zero {} => Nat.Zero {},
            Nat.Succ { previous: let k } => Nat.add(y, Nat.multiply(k, y))
        }
    }
    pub static additive: Monoid = Monoid { carrier: Nat, unit: Nat.Zero {}, op: Nat.add };
    pub static multiplicative: Monoid = Monoid {
        carrier: Nat, unit: Nat.Succ { previous: Nat.Zero {} }, op: Nat.multiply
    };
}

fn combine(m: Monoid, x: m, y: m) -> m { m(x, y) }
static one: Nat = Nat.multiplicative.unit;
static two: Nat.additive = combine(Nat.additive, one, one);
static product: Nat = combine(Nat.multiplicative, two, one);
static sum: Nat = combine(Nat.additive, two, one);

type Element[m: Monoid] { pub field value: m; }
fn combine_elements[m: Monoid](x: Element[m], y: Element[m]) -> m {
    m(x.value, y.value)
}
static first: Element[Nat.additive] = Element[Nat.additive] { value: two };
static second: Element[Nat.additive] = Element[Nat.additive] { value: one };
static indexed_sum: Nat = combine_elements(first, second);

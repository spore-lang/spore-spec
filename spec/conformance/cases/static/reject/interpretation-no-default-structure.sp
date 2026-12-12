type Monoid { pub field carrier: Type; as type = self.carrier; }
type Nat { pub static additive: Monoid = Monoid { carrier: Nat }; }
static wrong: Monoid = Nat;
